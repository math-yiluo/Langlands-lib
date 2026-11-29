import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.AllFieldBZ.Representation.Jacquet.Parabolic
import Langlands.Representation.Classification.TwoSegmentSocleShuffleJacquetStatement

/-! Full Jacquet multiplicities for two segment socles on one cuspidal line. -/

noncomputable section

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification (shuffleExponent)

universe uF uV uW

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The actual twists of the same supercuspidal in the positions of a shuffle. -/
def shuffleFactors {r m : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (S : Finset (Fin m)) (a₀ a₁ : ℝ) :
    letI := T.topology
    Fin m → SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier) :=
  letI := T.topology
  fun i =>
    (SupercuspidalRep.twist (T.determinantPowerCharacter r (shuffleExponent S a₀ a₁ i))
      (T.isOpen_ker_determinantPowerCharacter _ _) (T.ker_determinant_le_ker_determinantPowerCharacter _ _)
      A).obj

/-- The full equal-block Jacquet module of two segment socles has one composition
factor for each shuffle, counted with multiplicity when tensors are equivalent. -/
def TwoSegmentSocleShuffleJacquetStatement : Prop :=
  letI := T.topology
  ∀ (ρ : CuspidalDatum.{uV,uF} T)
    (A : SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := ρ.rank))
    (a₀ a₁ : ℝ) (m₀ m₁ : ℕ)
    (d : SegmentProductDatum.{uV,uF} T ((m₀ + m₁) * ρ.rank)) (h₂ : d.length = 2),
    ρ.IsRepresentedBy A → d.HasSegmentSocles →
    (d.segments ⟨0, by omega⟩).base = ρ.twist a₀ →
    (d.segments ⟨0, by omega⟩).length = m₀ →
    (d.segments ⟨1, by omega⟩).base = ρ.twist a₁ →
    (d.segments ⟨1, by omega⟩).length = m₁ →
      let C := BlockShape.uniform (m₀ + m₁) ρ.rank ρ.rank_pos
      let J := Rep.of ((T.normalizedJacquetFunctor C).obj d.induced).representation
      HasCompositionSeriesLength J ((m₀ + m₁).choose m₀) ∧
        ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
          (τ : Representation ℂ (C.Levi F.Carrier) W), τ.IsIrreducible →
          ∀ k : ℕ, HasJordanHolderMultiplicity J (Rep.of τ) k ↔
            k = Nat.card {S : Finset (Fin (m₀ + m₁)) // S.card = m₀ ∧
              Nonempty ((FiniteTensor.externalSmoothObject
                (shuffleFactors T A S a₀ a₁)).representation.Equiv τ)}

end Langlands.AllFieldBZ.Classification
