import Langlands.Endoscopy.Generic.UnitaryOrbit
import Langlands.Endoscopy.Tempered.GradedCompactStatement

/-! # Cocompact filtration stabilizers in quasi-split unitary groups -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open QuasiSplitUnitary Tempered Tempered.TraceCartan QuotientIntegration

/-- A split integral grading by a rational unitary Lie algebra element has
cocompact filtration stabilizer in the unitary group. -/
def UnitaryGradedCompactStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) n
    ∀ h : lieSpace a n,
    let W := fun j : ℤ => Module.End.eigenspace h.val.mulVecLin (j : Extension a)
    (⨆ i, W i) = ⊤ → iSupIndep W →
    ∃ P : Subgroup G, (∀ g, g ∈ P ↔ g.val.val ∈ weightMaps W 0) ∧
      CompactSpace (LeftQuotient P)

end Langlands.Endoscopy.UnitaryRegular
