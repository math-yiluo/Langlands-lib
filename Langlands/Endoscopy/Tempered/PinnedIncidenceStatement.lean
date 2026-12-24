import Langlands.Endoscopy.Generic.EvenProjection
import Langlands.Endoscopy.Generic.UnitaryProjection
import Langlands.Endoscopy.Generic.AdjointChart

/-! # The incidence test for the two classical Whittaker representatives -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Generic EvenShift

/-- The even model has a two-dimensional middle block. In the unitary model
all the blocks have size one. -/
def PinnedIncidenceStatement : Prop :=
  (∀ (F : Type) [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    letI := evenAdjoint m d
    ∀ (x X : EvenOrthogonal.lieSpace m d) (s : Fˣ),
    x.val = (2 : F)⁻¹ • shift m F → ‖(s : F)‖ < 1 →
    (x ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X))) ↔
      ∃ g : G, ∀ i j, level j < level i → (g • X).val i j = x.val i j)) ∧
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalGalois.localNormedField F
    letI := LocalField.FiniteExtension.normedField F (TraceCartan.Extension a)
    let G := QuasiSplitUnitary.groupOf (UnitaryRegular.conjugation a) (n+1)
    letI := unitaryAdjoint a (n+1)
    ∀ (x X : UnitaryRegular.lieSpace a (n+1)) (s : Fˣ),
    x.val = UnitaryRegular.opposite n (TraceCartan.Extension a) → ‖(s : F)‖ < 1 →
    (x ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X))) ↔
      ∃ g : G, ∀ i j, j < i → (g • X).val i j = x.val i j)

end Langlands.Endoscopy.Tempered
