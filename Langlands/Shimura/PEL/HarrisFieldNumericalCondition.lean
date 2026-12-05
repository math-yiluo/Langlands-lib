import Langlands.Shimura.PEL.HarrisNumericalWeilTower
import Langlands.Shimura.PEL.HarrisTaylorCMCentralTrace
import Langlands.Shimura.PEL.HarrisTaylorLieRank
import Langlands.AbelianScheme.StructureCohomologyVanishing

/-! # The determinant condition gives the numerical condition over a field -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {κ : Type} [Field κ] (p : Spec (.of κ) ⟶ Spec (.of F))
  (B : AbelianScheme (Spec (.of κ))) (i : A →ₐ[ℚ] End0 B)

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

/-- Over a field, the normalized Lie determinant condition implies the
Harris–Taylor numerical condition: the central trace follows from the
determinant, and the relative dimension of the abelian scheme, which exists
over a field, is then the rank forced by the trace of the identity. -/
theorem numericalCondition_of_lieDeterminant
    (hB : D.HarrisRationalLieDeterminantCondition C hΦ (D.harrisTaylorReflexStructure C p) B i) :
    HarrisTaylor.NumericalCondition L p E B i n := by
  have hdet := (D.harrisTaylorCMRationalLieDeterminantCondition_iff C p B i).mpr hB
  have htr := D.harrisTaylorCMRationalLieDeterminantCondition_centralTrace C p B i hdet
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field B
  have hge := HarrisTaylor.centralLieTraceCondition_relativeDimension_eq_totallyReal L F p B
    i n E htr g hg
  refine ⟨?_, htr⟩
  unfold HarrisTaylor.PrescribedRelativeDimension
  rw [← hge]
  exact hg

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
