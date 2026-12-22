import Langlands.Endoscopy.Generic.UnitaryOrbit

/-! # Contraction of nilpotent elements in the unitary Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open Generic QuasiSplitUnitary Tempered.TraceCartan Filter
open scoped _root_.Topology

/-- An adjoint contraction on the spectral integer lattice whose inverse
enlarges the lattice only in directions tangent to the orbit. -/
def UnitaryNilContractionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    letI := LocalField.FiniteExtension.ultrametric F (Extension a)
    let M := (NormedField.valuation (K := Extension a)).integer.matrix (n := Fin n)
    let G := groupOf (conjugation a) n
    let Y := lieSpace a n
    letI := unitaryAdjoint a n
    ∀ p : Fˣ, Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
      ∀ x : Y, x.val ∈ M → IsNilpotent x.val →
        ∃ g : G, (p⁻¹ • g • x).val ∈ M ∧
          ∀ s : Y, s.val ∈ M → ∃ u y : Y, (u - g⁻¹ • s).val ∈ M ∧
            u.val = y.val * x.val - x.val * y.val

end Langlands.Endoscopy.UnitaryRegular
