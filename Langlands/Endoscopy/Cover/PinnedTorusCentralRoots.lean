import Langlands.Endoscopy.Cover.PinnedTorusCentral
import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Torus points central in the rational points are killed by the simple roots

Let `p` be a split pinning of a group scheme `G` over a separably closed field `k`. A rational
point `t` of the torus of `p` whose image in `G` commutes with every rational point of `G` has
value `1` on every simple root (`SplitPinning.characterValues_root_eq_one_of_commute`); this is
the converse of `SplitPinning.commute_of_simpleRoot_characterValues_eq_one`. Consequently, if
`θ` is a pinned automorphism of `p` and `ι(t)⁻¹ θ(ι(t))` commutes with every rational point of
`G`, then the values of `t` on the simple roots are constant along the permutation of the simple
roots induced by `θ` (`SplitPinning.characterValues_root_indexEquiv_eq_of_commute`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]

/-- The value of a character at a product of rational torus points is the product of its
values. -/
theorem characterValues_mul_point {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (s s' : rationalPoints T.toGrp) (ν : characterLattice T) :
    characterValues (s * s') (Multiplicative.ofAdd ν) =
      characterValues s (Multiplicative.ofAdd ν) * characterValues s' (Multiplicative.ofAdd ν) := by
  rw [characterValues_apply, characterValues_apply, characterValues_apply, map_mul,
    Units.val_mul]

/-- Over a separably closed field, conjugation by a rational point of a smooth affine group
scheme that commutes with every rational point is the identity homomorphism. -/
theorem innerIso_hom_eq_id_of_commute [IsSepClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (n : rationalPoints G) (hn : ∀ g : rationalPoints G, Commute n g) :
    (G.innerIso n).hom = 𝟙 G := by
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  have h : (G.innerIso n).hom.hom.hom = 𝟙 G.X := by
    refine Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
      (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
        k G.X) fun g => ?_
    rw [comp_innerIso_hom, constantPoint_self, Category.comp_id, (hn g).eq, mul_inv_cancel_right]
  refine hom_ext_points fun U x => ?_
  rw [h, Grp.id_hom_hom]

namespace SplitPinning

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- **Central torus points are killed by the simple roots.** Let `p` be a split pinning of `G`
over a separably closed field and `t` a rational point of its torus whose image in `G` commutes
with every rational point of `G`. Then `α(t) = 1` for every simple root `α`. -/
theorem characterValues_root_eq_one_of_commute [IsSepClosed k] (p : SplitPinning G)
    (t : rationalPoints p.torus.toGrp)
    (ht : ∀ g : rationalPoints G, Commute (rationalPoints.map p.inclusion t) g)
    (a : p.rootIndex) (ha : a ∈ p.base.support) :
    characterValues t (Multiplicative.ofAdd (p.rootDatum.root a)) = 1 := by
  have := p.isConnectedReductive.smooth
  have hid := innerIso_hom_eq_id_of_commute _ ht
  have h := Langlands.Endoscopy.SimultaneousTransfer.targetMapLinear_innerIso_torusPoint
    p.inclusion t (p.rootDatum.root a) (p.pinning.rootVector ⟨a, ha⟩)
    (p.pinning.rootVector_mem ⟨a, ha⟩)
  rw [characterValue_constantPoint_eq_characterValues] at h
  change Lie.targetMapLinear (G.innerIso (rationalPoints.map p.inclusion t)).hom k _ = _ at h
  rw [hid] at h
  have hX : ∀ X : Additive (lieKernel G k), Lie.targetMapLinear (𝟙 G) k X = X := by
    intro X
    apply Additive.toMul.injective
    apply Subtype.ext
    change X.toMul.val ≫ (𝟙 G : G ⟶ G).hom.hom = X.toMul.val
    rw [Grp.id_hom_hom, Category.comp_id]
  rw [hX] at h
  apply smul_left_injective k (p.pinning.rootVector_ne_zero ⟨a, ha⟩)
  change _ • _ = (1 : k) • _
  rw [one_smul]
  exact h.symm

/-- **Simple-root values of a torus point central modulo a pinned automorphism.** Let `θ` be a
pinned automorphism of a split pinning `p` of `G` over a separably closed field, and `t` a
rational point of the torus of `p` such that `ι(t)⁻¹ θ(ι(t))` commutes with every rational point
of `G`, where `ι` is the inclusion of the torus. Then `t` has the same value on the simple roots
`α` and `θ(α)`. -/
theorem characterValues_root_indexEquiv_eq_of_commute [IsSepClosed k] (p : SplitPinning G)
    (θ : p.Iso p) (t : rationalPoints p.torus.toGrp)
    (hc : ∀ g : rationalPoints G, Commute ((rationalPoints.map p.inclusion t)⁻¹ *
      rationalPoints.map θ.groupIso.hom (rationalPoints.map p.inclusion t)) g)
    (a : p.rootIndex) (ha : a ∈ p.base.support) :
    characterValues t (Multiplicative.ofAdd (p.rootDatum.root (θ.indexEquiv a))) =
      characterValues t (Multiplicative.ofAdd (p.rootDatum.root a)) := by
  have hsq : rationalPoints.map θ.groupIso.hom (rationalPoints.map p.inclusion t) =
      rationalPoints.map p.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t) := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
      rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, θ.square, Grp.comp_hom_hom,
      Category.assoc]
  have hs := p.characterValues_root_eq_one_of_commute
    (t⁻¹ * rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t)
    (fun g => by rw [map_mul, map_inv, ← hsq]; exact hc g)
    (θ.indexEquiv a) ((θ.simple_iff a).mp ha)
  have hroot : θ.torusIso.hom ≫ p.rootDatum.root (θ.indexEquiv a) = p.rootDatum.root a := by
    rw [← θ.root_eq a]
    exact (characterLattice.congr θ.torusIso).symm_apply_apply (p.rootDatum.root a)
  have key : characterValues (rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t)
      (Multiplicative.ofAdd (p.rootDatum.root (θ.indexEquiv a))) =
      characterValues t (Multiplicative.ofAdd (p.rootDatum.root (θ.indexEquiv a))) := by
    rw [← mul_inv_cancel_left t (rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t),
      characterValues_mul_point, hs, mul_one]
  rw [characterValues_map_groupHom, hroot] at key
  exact key.symm

end SplitPinning

end Langlands.GroupScheme
