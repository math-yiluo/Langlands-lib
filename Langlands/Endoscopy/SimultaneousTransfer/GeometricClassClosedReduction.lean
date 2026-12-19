import Langlands.Endoscopy.SimultaneousTransfer.GeometricClass
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariski
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeMaps

/-! # Closed geometric twisted classes from Zariski closedness over the algebraic closure

`geometricClassClosed_of_twistedClassZariskiClosed` derives `GeometricClassClosedStatement`
from `TwistedClassZariskiClosedStatement` applied to the base change of `G` to the algebraic
closure `F̄` of `F`. The closed subset `Z` of `G_F̄` given there has closed image in `G` because
`G_F̄ → G` is integral, the rational points of `G` over that image are exactly the geometric
class (`eq_rationalExtend_of_fst_eq`), and the rational points lying in a Zariski closed set are
closed in `G(F)` (`isClosed_setOf_rationalPoint_mem`).
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u

section ZariskiClosed

/-- The rational points of an affine scheme over a topological field `F` whose underlying point
lies in a Zariski closed subset form a closed subset of the rational points. -/
theorem isClosed_setOf_rationalPoint_mem (F : Type u) [Field F] [TopologicalSpace F]
    [T1Space F] (X : Over (Spec (CommRingCat.of F))) [IsAffine X.left]
    (W : Set X.left) (hW : IsClosed W) :
    @IsClosed (RationalPoint F X) (rationalPointTopology F X)
      {y | y.left (IsLocalRing.closedPoint F) ∈ W} := by
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  let e := X.left.isoSpec
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1
    (hW.preimage e.inv.continuous)
  have key : ∀ y : RationalPoint F X, y.left (IsLocalRing.closedPoint F) ∈ W ↔
      ∀ f ∈ s, rationalPointEvaluation F X y f = 0 := by
    intro y
    have hspec := affineSchemePointEquiv_spec F F (rationalPointEquiv F X y)
    rw [rationalPointEquiv_left] at hspec
    have hmem : y.left (IsLocalRing.closedPoint F) ∈ W ↔
        e.hom (y.left (IsLocalRing.closedPoint F)) ∈ e.inv ⁻¹' W := by
      rw [Set.mem_preimage, Scheme.hom_inv_apply]
    have hpt : e.hom (y.left (IsLocalRing.closedPoint F)) =
        Spec.map (CommRingCat.ofHom (affineSchemePointEquiv F X F
          (rationalPointEquiv F X y)).toAlgHom.toRingHom) (IsLocalRing.closedPoint F) := by
      rw [hspec]
      rfl
    rw [hmem]
    refine (Set.ext_iff.1 hs _).trans ?_
    rw [hpt]
    refine (PrimeSpectrum.mem_zeroLocus _ _).trans (forall₂_congr fun f _ => ?_)
    change (affineSchemePointEquiv F X F (rationalPointEquiv F X y)).toAlgHom.toRingHom f ∈
      IsLocalRing.maximalIdeal F ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
    rfl
  have : {y : RationalPoint F X | y.left (IsLocalRing.closedPoint F) ∈ W} =
      ⋂ f ∈ s, (fun y => rationalPointEvaluation F X y f) ⁻¹' {0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, key]
  rw [this]
  exact isClosed_biInter fun f _ =>
    isClosed_singleton.preimage ((continuous_apply f).comp (rationalPointEvaluation F X).continuous)

end ZariskiClosed

section Fibre

open GaloisPointComparison

/-- For a field extension `L/k` and a rational point `y` of `G`, the only point of the base
change `G_L` lying over the underlying point of `y` is the underlying point of the extended
rational point `y_L`. -/
theorem eq_rationalExtend_of_fst_eq (k L : Type u) [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) (y : rationalPoints G)
    (z : ↥(pullback G.X.hom (baseMap k L)))
    (hz : pullback.fst G.X.hom (baseMap k L) z = y.left (IsLocalRing.closedPoint k)) :
    z = (rationalExtend k L G y).left (IsLocalRing.closedPoint L) := by
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := y.left) (g := pullback.fst G.X.hom (baseMap k L)) (IsLocalRing.closedPoint k) z hz.symm
  have hcomm : baseMap k L ≫ y.left =
      (rationalExtend k L G y).left ≫ pullback.fst G.X.hom (baseMap k L) :=
    (rationalExtend_fst k L G y).symm
  have hy : y.left ≫ G.X.hom = 𝟙 _ := Over.w y
  have : IsIso (y.left ≫ G.X.hom) := by rw [hy]; infer_instance
  let q := (pullbackRightPullbackFstIso G.X.hom (baseMap k L) y.left).hom ≫
    pullback.snd (y.left ≫ G.X.hom) (baseMap k L)
  have : Subsingleton ↥(pullback y.left (pullback.fst G.X.hom (baseMap k L))) :=
    q.homeomorph.injective.subsingleton
  rw [← hw, Subsingleton.elim w (pullback.lift _ _ hcomm (IsLocalRing.closedPoint L))]
  exact congrArg (fun f : Spec (CommRingCat.of L) ⟶ _ => f (IsLocalRing.closedPoint L))
    (pullback.lift_snd _ _ hcomm)

end Fibre

/-- `GeometricClassClosedStatement` follows from `TwistedClassZariskiClosedStatement` applied
over the algebraic closure. -/
theorem geometricClassClosed_of_twistedClassZariskiClosed
    (h : TwistedClassZariskiClosedStatement.{u}) : GeometricClassClosedStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG θ hθ p hp
  let bm := toAlgebraicClosure F
  let b := GroupScheme.baseChange bm
  let G' := b.obj G
  have : IsAffineHom G'.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom bm))
  have : IsAffine G'.X.left := inferInstanceAs (IsAffine (pullback G.X.hom bm))
  have : LocallyOfFiniteType G'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom bm))
  let e := GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G
  have hadj : (b.mapIso (adjointAt θ p)).hom = (adjointAt (b.mapIso θ) (e p)).hom := by
    simp only [adjointAt, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
    rw [baseChange_innerIso_hom, rationalExtend_eq_baseChangeBasePoint]
  obtain ⟨Z, hZ, hZp⟩ := h (AlgebraicClosure F) G' hG.baseChange_toAlgebraicClosure
    (b.mapIso θ) hθ (e p) (by
      obtain ⟨B, T, i, j, hij, e', d, h1, h2⟩ := hp
      exact ⟨B, T, i, j, hij, e', d, hadj ▸ h1, hadj ▸ h2⟩)
  have hclosed : IsClosedMap (pullback.fst G.X.hom bm) := by
    have : IsIntegralHom bm :=
      IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
    exact Scheme.Hom.isClosedMap _
  have key : geometricClass θ p =
      {y | y.left (IsLocalRing.closedPoint F) ∈ pullback.fst G.X.hom bm '' Z} := by
    ext y
    change (∃ g, e y = _) ↔ _
    rw [← hZp (e y)]
    constructor
    · intro hy
      refine ⟨_, hy, ?_⟩
      refine (congrArg (fun f => f (IsLocalRing.closedPoint (AlgebraicClosure F)))
        (GaloisPointComparison.rationalExtend_fst F (AlgebraicClosure F) G y)).trans ?_
      exact (Scheme.Hom.comp_apply _ _ _).trans
        (congrArg y.left (Subsingleton.elim (α := ↥(Spec (CommRingCat.of F))) _ _))
    · rintro ⟨z, hz, hzy⟩
      rwa [← eq_rationalExtend_of_fst_eq F (AlgebraicClosure F) G y z hzy]
  rw [key]
  exact isClosed_setOf_rationalPoint_mem F G.X _ (hclosed Z hZ)

end Langlands.Endoscopy.SimultaneousTransfer
