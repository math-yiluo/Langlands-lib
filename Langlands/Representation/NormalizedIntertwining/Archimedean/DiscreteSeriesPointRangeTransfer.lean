import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInternalKernel
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteAdjacentInverse

/-! # Transfer of range equality under normalized precomposition -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two regular normalized values from a common intermediate source can use the
same regular first permutation. If the first value has the same range after
precomposition, then so does the second whenever its kernel contains the first. -/
def DiscreteSeriesRangeTransferFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (p w z : Equiv.Perm (Fin B.length)),
    let B' := permutedShape B p
    let π' := permutedBlocks (B := B) p π
    let s' := permutedParameter (B := B) p s
    ∀ (P : InducedMap π s π' s')
      (A : InducedMap π' s' (permutedBlocks (B := B') w π') (permutedParameter (B := B') w s'))
      (D : InducedMap π' s' (permutedBlocks (B := B') z π') (permutedParameter (B := B') z s'))
      (L : InducedMap π s (permutedBlocks (w * p) π) (permutedParameter (w * p) s))
      (M : InducedMap π s (permutedBlocks (z * p) π) (permutedParameter (z * p) s)),
      IsNormalizedValue S a p π s P →
      IsNormalizedValue S a (B := B') w π' s' A →
      IsNormalizedValue S a (B := B') z π' s' D →
      IsNormalizedValue S a (w * p) π s L →
      IsNormalizedValue S a (z * p) π s M →
      LinearMap.ker A.val ≤ LinearMap.ker D.val →
      inducedFunctionRange L = inducedFunctionRange A →
      inducedFunctionRange M = inducedFunctionRange D

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 2400000 in
private theorem rangeTransfer (hC : DiscreteSeriesNormalizedCocycleFor F S) :
    DiscreteSeriesRangeTransferFor F S := by
  intro a N B π s hπ p w z B' π' s' P A D L M hP hA hD hL hM hker hRange
  have hLcomp := normalizedValue_compAt (hC a N B π hπ p w) s hP hA hL
  have hMcomp := normalizedValue_compAt (hC a N B π hπ p z) s hP hD hM
  have hLrange : LinearMap.range L.val = LinearMap.range A.val :=
    le_antisymm (range_le_of_inducedFunctionRange_subset (A := L) (A' := A) hRange.le)
      (range_le_of_inducedFunctionRange_subset (A := A) (A' := L) hRange.symm.le)
  rw [hLcomp] at hLrange
  have hMrange : LinearMap.range M.val = LinearMap.range D.val :=
    hMcomp ▸ range_comp_eq_range_of_ker_le P.val A.val D.val hker hLrange
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    have hf := LinearMap.mem_range_self M.val f
    rw [hMrange] at hf
    obtain ⟨y, hy⟩ := hf
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨f, rfl⟩
    have hf := LinearMap.mem_range_self D.val f
    rw [← hMrange] at hf
    obtain ⟨y, hy⟩ := hf
    exact ⟨y, congrArg Subtype.val hy⟩

/-- Range transfer over the real and complex fields. -/
def DiscreteSeriesRangeTransferStatement : Prop :=
  DiscreteSeriesRangeTransferFor ℝ realParameterSystem ∧
  DiscreteSeriesRangeTransferFor ℂ complexParameterSystem

theorem discreteSeriesRangeTransfer : DiscreteSeriesRangeTransferStatement :=
  ⟨rangeTransfer realDiscreteSeriesNormalizedCocycle,
    rangeTransfer ComplexAdjacent.discreteSeriesNormalizedCocycle_complex⟩

end Langlands.NormalizedIntertwining.Archimedean
