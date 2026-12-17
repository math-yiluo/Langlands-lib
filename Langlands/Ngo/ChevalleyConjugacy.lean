import Langlands.Ngo.ChevalleyChart
import Langlands.Ngo.ChevalleyCell

/-! # Values of Weyl invariants on conjugate toral vectors -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo.Chevalley

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "iT" => p.inclusion.hom.hom

private theorem normalizer_weyl (n : normalizerPoints p.inclusion) :
    ∃ w : p.rootDatum.weylGroup, ∀ χ : characterLattice p.torus,
      w • χ = (normalizingAut p.inclusion n).inv ≫ χ := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have himage := (weylGroup k G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1
  have hmem : weylAction p.inclusion n ∈ weylImage p.inclusion := ⟨n, rfl⟩
  rw [himage] at hmem
  obtain ⟨w, hw, he⟩ := Subgroup.mem_map.mp hmem
  exact ⟨⟨w, hw⟩, fun χ => DFunLike.congr_fun he χ⟩

variable {A : Type u} [CommRing A] [Algebra k A]
    {ξ ζ : lieKernel p.torus.toGrp A} {x y : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}

private theorem equal_of_intertwining (g : Lie.AffinePoints G A)
    (h : ∀ (W : Over (Spec (CommRingCat.of k))) (i : W ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)))
      (a b : W ⟶ p.torus.toGrp.X), (i ≫ g) * (a ≫ iT) = (b ≫ iT) * (i ≫ g) → a = b)
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ζ) : ξ = ζ := by
  apply Subtype.ext
  have he := congrArg (fun v : Additive (lieKernel G A) => v.toMul.val) hg
  change Lie.constant G g * (ξ.val ≫ iT) * (Lie.constant G g)⁻¹ = ζ.val ≫ iT at he
  exact h _ ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k A A)).op)
    ξ.val ζ.val (mul_inv_eq_iff_eq_mul.mp he)

private theorem local_conjugacy [IsLocalRing A] (g : Lie.AffinePoints G A)
    (hx : IsToralTangent ξ x) (hy : IsToralTangent ζ y)
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ζ)
    (f : toralInvariants k p.rootDatum) : x f.val = y f.val := by
  obtain ⟨n, hn⟩ := cell_intertwining p g
  obtain ⟨w, hw⟩ := normalizer_weyl p n
  obtain ⟨zeta, hzeta, ha⟩ := normalizer_action p n w hw hy
  have hξzeta : ξ = zeta := equal_of_intertwining p _ hn (by rw [adjoint_mul, hg, ha])
  subst zeta
  rw [hx.unique hzeta, AlgHom.comp_apply, f.property w]

private theorem eq_of_local_maps (x y : A)
    (h : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [Algebra k B] (l : A →ₐ[k] B),
      l x = l y) : x = y := by
  refine Module.eq_of_localization_maximal (R := A)
    (fun P _ => Localization.AtPrime P)
    (fun P _ => Algebra.linearMap A (Localization.AtPrime P)) x y ?_
  intro P _
  exact h _ (IsScalarTower.toAlgHom k A (Localization.AtPrime P))

/-- Conjugate toral vectors give equal values on every Weyl invariant, also over
nonreduced test algebras. -/
theorem conjugacy (g : Lie.AffinePoints G A) (hx : IsToralTangent ξ x) (hy : IsToralTangent ζ y)
    (hg : adjoint G A g (toralVector p ξ) = toralVector p ζ) (f : toralInvariants k p.rootDatum) :
    x f.val = y f.val := by
  apply eq_of_local_maps (k := k)
  intro B _ _ _ l
  have hl := congrArg (lieKernelMapLinear G l) hg
  rw [adjoint_naturality, vector_map, vector_map] at hl
  exact local_conjugacy p (Lie.affineMap G l g)
    (tangent_map p hx l) (tangent_map p hy l) hl f

end Langlands.Ngo.Chevalley
