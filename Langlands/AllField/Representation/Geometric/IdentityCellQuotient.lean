import Langlands.AllField.Representation.Geometric.IdentityCellQuotientStatement
import Langlands.AllField.Representation.Geometric.PadicParabolicBruhatProof
import Langlands.AllField.Representation.Geometric.ParabolicSupportGradedProof
import Langlands.AllField.Representation.Geometric.StandardIntersectionsProof
import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.Representation.Geometric.ClosedOrbitLast
import Langlands.Representation.Geometric.IdentityCellQuotientProof

/-! The identity-cell quotient of the normalized geometric lemma over local fields. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.AllField.Geometric

open Langlands.GeneralLinear Langlands.AllField.GeneralLinear
open Langlands.Geometric (BlockRefinement IsIntersectionRefinement MinimalRepresentatives
  closedSubgroupOrbitOrdering_of_finiteOrbitOrdering cosetOrbit identityRepresentative
  minimalPermutationOrdering moveLastPermutation moveLastPermutation_last refinedLevi sourceLevi)

universe uF uV

section ClosedOrbit

variable {F : Type uF} [Field F] (T : LocalFieldData F) {n : ℕ} (B C : BlockShape n)

/-- The identity orbit is the image of the intersection of the target parabolic
with the integral group under the quotient by the source parabolic. -/
private theorem cosetOrbit_one_eq_image :
    letI := T.topology
    letI := T.valuativeRel
    cosetOrbit (B.parabolic F) (C.parabolic F) 1 =
      Induction.quotientMap (B.parabolic F) ''
        ((C.parabolic F : Set (GeneralLinear n F)) ∩
          (Iwasawa.integralRange (ValuativeRel.valuation F) n :
            Set (GeneralLinear n F))) := by
  let := T.topology
  let := T.valuativeRel
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨k, hk, hup⟩ :=
      Iwasawa.exists_mul_upperTriangular (ValuativeRel.valuation F) n
        (q : GeneralLinear n F)
    have hB : (q : GeneralLinear n F) * k ∈ B.parabolic F :=
      B.mem_parabolic_of_isUpperTriangular _ hup
    have hC : (q : GeneralLinear n F) * k ∈ C.parabolic F :=
      C.mem_parabolic_of_isUpperTriangular _ hup
    have hkC : k ∈ C.parabolic F := by
      simpa using (C.parabolic F).mul_mem ((C.parabolic F).inv_mem q.property) hC
    refine ⟨k⁻¹, ⟨(C.parabolic F).inv_mem hkC, inv_mem hk⟩, Quotient.sound ?_⟩
    change QuotientGroup.rightRel _ k⁻¹ (1⁻¹ * (q : GeneralLinear n F))
    rwa [QuotientGroup.rightRel_apply, inv_inv, inv_one, one_mul]
  · rintro ⟨k, ⟨hkC, -⟩, rfl⟩
    exact ⟨⟨k, hkC⟩, by simp⟩

/-- The identity orbit is closed in the Hausdorff quotient `P_B \ GL_n(F)`. -/
private theorem isClosed_cosetOrbit_one :
    letI := T.topology
    IsClosed (cosetOrbit (B.parabolic F) (C.parabolic F) 1) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := QuotientIntegration.leftQuotient_t2Space (B.parabolic F) (B.isClosed_parabolic F)
  rw [cosetOrbit_one_eq_image T B C]
  exact (((Langlands.AllField.Parabolic.isCompact_integralRange T n).inter_left
    (C.isClosed_parabolic F)).image continuous_quotient_mk').isClosed

/-- Equal refinements give the same normalized geometric-piece functor. -/
private theorem geometricPieceFunctor_refinement_congr (w : Equiv.Perm (Fin n))
    {S₁ S₂ : BlockRefinement B} {R₁ R₂ : BlockRefinement C}
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (h₁ : sourceLevi F B C w = refinedLevi F B S₁)
    (h₂ : sourceLevi F C B w⁻¹ = refinedLevi F C R₁)
    (h₃ : sourceLevi F B C w = refinedLevi F B S₂)
    (h₄ : sourceLevi F C B w⁻¹ = refinedLevi F C R₂) :
    geometricPieceFunctor.{uF,uV} T B C w S₁ R₁ h₁ h₂ =
      geometricPieceFunctor.{uF,uV} T B C w S₂ R₂ h₃ h₄ := by
  subst hS
  subst hR
  rfl

end ClosedOrbit

/-- The normalized induction-Jacquet composite maps naturally onto the
identity geometric piece, with surjective components (Zelevinsky 1980, 1.3). -/
theorem identityCellQuotient : IdentityCellQuotientStatement.{uF,uV} := by
  intro F _ T n hn B C S R hS hR
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearNonarchimedean n
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearT2Space n
  let := T.generalLinearSigmaCompactSpace n
  let P := B.parabolic F
  let Q := C.parabolic F
  have hBruhat := padicParabolicBruhat.{uF} F n hn B C
  have hfinite : Finite (DoubleCoset.Quotient
      (P : Set (GeneralLinear n F)) (Q : Set (GeneralLinear n F))) :=
    Finite.of_surjective _ hBruhat.surjective
  obtain ⟨k, ⟨s⟩⟩ :=
    (closedSubgroupOrbitOrdering_of_finiteOrbitOrdering
      Langlands.Topology.finiteOrbitOrdering) (GeneralLinear n F)
      P Q (B.isClosed_parabolic F) (C.isClosed_parabolic F) hfinite
  obtain ⟨e₀, s₀, hs₀⟩ := minimalPermutationOrdering B C s hBruhat
  let w₁ := identityRepresentative B C
  let p := e₀.symm w₁
  have hp : e₀ p = w₁ := e₀.apply_symm_apply w₁
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos p).ne'
  -- Move the closed identity orbit to the end of the ordering.
  have hclosed : IsClosed (cosetOrbit P Q (s₀.representative p)) := by
    rw [hs₀, hp]
    change IsClosed (cosetOrbit P Q (permutation n F 1))
    rw [map_one]
    exact isClosed_cosetOrbit_one T B C
  let t := s₀.closedOrbitLast p hclosed
  let e := (moveLastPermutation p).trans e₀
  have ht (i : Fin (m + 1)) : t.representative i = permutation n F (e i).val :=
    hs₀ (moveLastPermutation p i)
  let i := Fin.last m
  have hi : i.succ = Fin.last (m + 1) := Fin.ext rfl
  have hei : e i = w₁ := by
    change e₀ (moveLastPermutation p (Fin.last m)) = w₁
    rw [moveLastPermutation_last]
    exact hp
  -- Use the supplied refinements at the identity and standard refinements elsewhere.
  choose S₀ hS₀ using fun w =>
    (padicStandardIntersectionsTheorem.{uF} F n hn B C w).1
  choose R₀ hR₀ using fun w =>
    (padicStandardIntersectionsTheorem.{uF} F n hn B C w).2
  let S' : MinimalRepresentatives B C → BlockRefinement B :=
    fun w => if w = w₁ then S else S₀ w
  let R' : MinimalRepresentatives B C → BlockRefinement C :=
    fun w => if w = w₁ then R else R₀ w
  have hS' (w : MinimalRepresentatives B C) :
      IsIntersectionRefinement (F := F) B C w.val (S' w) := by
    by_cases hw : w = w₁
    · subst w
      rw [show S' w₁ = S from ite_eq_left rfl]
      exact hS
    · rw [show S' w = S₀ w from ite_eq_right hw]
      exact hS₀ w
  have hR' (w : MinimalRepresentatives B C) :
      IsIntersectionRefinement (F := F) C B w.val⁻¹ (R' w) := by
    by_cases hw : w = w₁
    · subst w
      rw [show R' w₁ = R from ite_eq_left rfl]
      exact hR
    · rw [show R' w = R₀ w from ite_eq_right hw]
      exact hR₀ w
  obtain ⟨iso⟩ := padicParabolicSupportGradedTheorem.{uF,uV}
    F T n hn B C (m + 1) e t ht S' R' hS' hR' i
  have hpiece (w : MinimalRepresentatives B C) (hw : w = w₁) :
      geometricPieceFunctor T B C w.val (S' w) (R' w) (hS' w).2.1 (hR' w).2.1 =
        geometricPieceFunctor T B C 1 S R hS.2.1 hR.2.1 := by
    subst w
    exact geometricPieceFunctor_refinement_congr T B C 1
      (ite_eq_left rfl : S' w₁ = S) (ite_eq_left rfl : R' w₁ = R) _ _ _ _
  rw [← hpiece (e i) hei]
  let filtration := parabolicJacquetSupportFiltration.{uF,uV} T B C t
  exact ⟨filtration.lastGradedProjection i hi ≫ iso.hom, fun A =>
    surjective_app_comp_iso_hom _ iso A (filtration.lastGradedProjection_surjective i hi A)⟩

end Langlands.AllField.Geometric
