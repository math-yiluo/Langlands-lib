import Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalFrameRestrictionProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalProductProof
import Langlands.Endoscopy.GenericIntertwining.PadicParameterRealizationProof
import Langlands.Endoscopy.Classical.TitsProductProof
import Langlands.Endoscopy.Classical.TitsSplitBCGeometryProof
import Langlands.Endoscopy.Classical.TitsUnitaryProof
import Langlands.Endoscopy.Classical.TitsEvenFullGeometryProof

/-! # Products of normalized Weyl operators on the p-adic matrix models -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open ClassicalTits Aubert.General
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v a l g d f

/-- The equation for the representatives determines the right discrepancy. -/
private theorem product_unique {G : Type g} [Group G] [TopologicalSpace G]
    {D D' D'' : Parabolic G} {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''}
    (p q : LiftProduct r s t) : p = q := by
  have hz : p.z = q.z := Subtype.ext (mul_left_cancel (p.rep.symm.trans q.rep))
  cases p
  cases q
  cases hz
  rfl

/-- Realizations over the field of the group suffice. The pinned matrices
fix the correction on the three lifts that occur in the operator formula. -/
theorem modelProduct_of_geometry {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {ψ : AdditiveCharacter F E} (C : PadicClassical.Constants.{u,v} F E ψ)
    (F₀ : Type f) [Field F₀] [Algebra E.field F₀]
    {K : Type l} [Field K] [CharZero K] [Algebra F₀ K] [Algebra E.field K]
    [IsScalarTower E.field F₀ K] {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {k : Kind} {n : ℕ} {U : Frame k n K G} {L M N : Levi k n} {D D' D'' : Parabolic G}
    (h : U.Realizes L D F₀) (hm : U.Realizes M D' F₀) (hn : U.Realizes N D'' F₀) :
    ModelProduct.{u,v,a,l,g,d} C U L M N D D' D'' := by
  intro hf a b _ _ ha hb P x c A R hP hR S _ m φ _ ρ ξ τ Mo _ J _ _ _ htorus
    r s t hr hs ht pr V _ _ π hir ho Rπ Rπ' hmul hconj
  have h' := ClassicalFrame.restrict E.field F₀ h
  obtain ⟨q⟩ := (ClassicalTits.productLaw k n E.field K G U L M N D h' hm.2.1 hn.2.1
    a b ha hb).2.2 D' D'' r s t hr.1 hs.1 ht.1
  -- Both the conjugation identity and the final cast use the supplied product.
  have he : pr = q.p := product_unique pr q.p
  subst pr
  refine classicalProduct F C.e C.ε C.system E ψ C.μ C.w C.neg C.Φ L M N hf
    a b P x c A R hP hR J h' q π Rπ Rπ' ?_ hmul hconj
  rw [htorus]
  exact ho.central h' hir

attribute [local instance] SplitBC.padic_charZero

/-- AGIKMS, Proposition 1.7.2, for the four p-adic families at a fixed parameter
with the two same-Levi identities of §A.6. -/
theorem classicalModelProduct : ClassicalModelProductStatement.{u,v,a,l,g,d} := by
  intro p _ F E ψ C
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F₀ _ b n c c' c''
    exact modelProduct_of_geometry C F₀.Carrier (BC.geometry F₀ b n c).1
      (BC.geometry F₀ b n c').1 (BC.geometry F₀ b n c'').1
  · intro F₀ E₀ _ _ _ _ b n c c' c''
    let : Algebra E.field E₀.Carrier :=
      ((algebraMap F₀.Carrier E₀.Carrier).comp (algebraMap E.field F₀.Carrier)).toAlgebra
    let : IsScalarTower E.field F₀.Carrier E₀.Carrier :=
      ClassicalFrame.compositeTower E.field F₀.Carrier E₀.Carrier
    exact modelProduct_of_geometry C F₀.Carrier (Unitary.geometry F₀ E₀ b n c).1
      (Unitary.geometry F₀ E₀ b n c').1 (Unitary.geometry F₀ E₀ b n c'').1
  · intro F₀ _ m δ K _ _ _ ϖ hϖ f f' f''
    let : Algebra E.field K :=
      ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
    let : IsScalarTower E.field F₀.Carrier K := ClassicalFrame.compositeTower E.field F₀.Carrier K
    exact modelProduct_of_geometry C F₀.Carrier (Even.geometry F₀ m δ K ϖ hϖ f).1
      (Even.geometry F₀ m δ K ϖ hϖ f').1 (Even.geometry F₀ m δ K ϖ hϖ f'').1
  · intro F₀ _ m δ K _ _ _ ϖ hϖ f f' f'' D D' D'' _ hM _ _ hM' _ _ hM'' _
    let : Algebra E.field K :=
      ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
    let : IsScalarTower E.field F₀.Carrier K := ClassicalFrame.compositeTower E.field F₀.Carrier K
    exact modelProduct_of_geometry C F₀.Carrier (Even.fullGeometry F₀ m δ K ϖ hϖ f D hM).1
      (Even.fullGeometry F₀ m δ K ϖ hϖ f' D' hM').1 (Even.fullGeometry F₀ m δ K ϖ hϖ f'' D'' hM'').1

end Langlands.Endoscopy.GenericIntertwining
