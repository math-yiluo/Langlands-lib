import Langlands.LocalField.TameLaurentCoordinates
import Langlands.LocalField.TameLaurentPi

/-! # Normalization of a product of tame Laurent series extensions -/

open Module

namespace Langlands.LocalField.TameLaurent

universe u v w

/-- Choose the coordinates separately and apply the componentwise description
of integral closure. -/
theorem productNormalization (K : Type u) [Field K] [IsAlgClosed K]
    {ι : Type w} [Finite ι] (L : ι → Type v) [∀ i, Field (L i)]
    [∀ i, Algebra (LaurentSeries K) (L i)] [∀ i, Algebra (PowerSeries K) (L i)]
    [∀ i, IsScalarTower (PowerSeries K) (LaurentSeries K) (L i)]
    [∀ i, FiniteDimensional (LaurentSeries K) (L i)]
    (he : ∀ i, (finrank (LaurentSeries K) (L i) : K) ≠ 0) :
    ProductNormalizationStatement K L he := by
  let c : ∀ i, Coordinates K (L i) := fun i => Classical.choice (coordinates K (L i) (he i))
  obtain ⟨φ, hφ⟩ := integralClosurePi (PowerSeries K) L
  refine ⟨c, φ.toRingEquiv.trans (RingEquiv.piCongrRight fun i => (c i).integerEquiv), ?_⟩
  intro a i
  exact ((c i).integer_map (φ a i)).trans (congrArg (c i).fieldEquiv (hφ a i))

end Langlands.LocalField.TameLaurent
