import Langlands.Endoscopy.Generic.AdjointChart

/-! # Orbit sections and commutator ranks at regular nilpotent points -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Filter MulAction Tempered.TraceCartan QuasiSplitUnitary Module

/-- At the long nilpotent strings of the even orthogonal and unitary Lie
algebras the orbit map has a section continuous at the base point. The
commutator endomorphism has the indicated regular orbit dimension. -/
def ClassicalSectionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    (∀ (m : ℕ) (d : Fˣ),
      let G := evenPoints m d
      let Y := EvenOrthogonal.lieSpace m d
      letI := evenLinearAdjoint m d
      ∀ x : Y, IsNilpotent x.val → x.val ^ (2*m) ≠ 0 →
        (∃ D : Y →ₗ[F] Y, (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
          finrank F (LinearMap.range D) = 2*m*(m+1)) ∧
        ∃ s : Y → G, s x = 1 ∧ ContinuousAt s x ∧
          ∀ᶠ y in 𝓝 x, y ∈ orbit G x → s y • x = y) ∧
    (∀ (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
      letI := LocalField.FiniteExtension.normedField F (Extension a)
      let G := groupOf (UnitaryRegular.conjugation a) (n+1)
      let Y := UnitaryRegular.lieSpace a (n+1)
      letI := unitaryLinearAdjoint a (n+1)
      ∀ x : Y, IsNilpotent x.val → x.val ^ n ≠ 0 →
        (∃ D : Y →ₗ[F] Y, (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
          finrank F (LinearMap.range D) = (n+1)*n) ∧
        ∃ s : Y → G, s x = 1 ∧ ContinuousAt s x ∧
          ∀ᶠ y in 𝓝 x, y ∈ orbit G x → s y • x = y)

end Langlands.Endoscopy.Generic
