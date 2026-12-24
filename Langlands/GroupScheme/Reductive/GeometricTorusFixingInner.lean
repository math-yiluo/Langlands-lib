import Langlands.Endoscopy.LocalDuality.PinnedDuality
import Langlands.GroupScheme.Reductive.PinnedInnerWeylCriterion
import Langlands.GroupScheme.Adjoint.ExistenceProof

/-! # Geometric automorphisms fixing a maximal torus are inner -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.GroupScheme

variable {F : Type} [Field F] [CharZero F]

local notation "K" => AlgebraicClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- Let `G` be a connected reductive group over a field `F` of characteristic zero with a maximal
torus `i : T → G`. An automorphism of `G` over an algebraic closure of `F` that restricts to the
identity on the base change of `T` is conjugation by a rational point of that base change. -/
theorem exists_innerIso_of_comp_baseChange_eq {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (ψ : (BC).obj G ≅ (BC).obj G)
    (hψ : (BC).map i ≫ ψ.hom = (BC).map i) :
    ∃ n : rationalPoints ((BC).obj G), ((BC).obj G).innerIso n = ψ := by
  have := hG.isAffineHom
  let d := Langlands.Endoscopy.LocalDuality.maximalPinning F K T hi.1 G hG i hi
  let p := d.toSplitPinning
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence K _ p.isConnectedReductive
  have hf : p.inclusion ≫ ψ.hom =
      CommGroupScheme.groupHom (Iso.refl p.torus).hom ≫ p.inclusion := by
    change (BC).map i ≫ ψ.hom = _
    rw [hψ]
    exact (Category.id_comp _).symm
  obtain ⟨x, hx⟩ := (p.exists_adjointPoint_iff_mem_weylGroup hq ψ (Iso.refl p.torus) hf 1
    (fun χ => by simp)).mpr (one_mem _)
  exact (IsFppfLocallyInner.of_adjointPoint q hq.isFppfQuotient hq.innerAction
    hq.innerAction_restrict x hx).exists_innerIso_of_isAlgClosed

end Langlands.GroupScheme
