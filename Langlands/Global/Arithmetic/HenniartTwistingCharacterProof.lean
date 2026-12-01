import Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction
import Langlands.Global.Arithmetic.CMHalfWeightCharacterProof
import Langlands.Global.Arithmetic.HarrisDatumArchimedean

/-!
# Henniart's twisting character on a CM field

Henniart (2001), §5.12: every CM field `F` has a Hecke character `φ` with `φ ∘ c = φ⁻¹`
whose component at every infinite place `v`, read through `extensionEmbedding v`, is
`z ↦ (z / |z|)^{±1}` (`HenniartTwistingCharacterStatement`). The proof here takes the
weight-one character of `cmHalfWeightCharacter` for the infinity type with exponent `1`
at the chosen embedding `v.embedding` of every infinite place `v` and `0` at its
conjugate, with no prescribed unramified places. Its component at every infinite place
is `z ↦ z / |z|`, so the sign is `+1` at every place.
-/

noncomputable section

namespace Langlands.Global.Harris

open NumberField InfinitePlace.Completion

namespace HenniartTwisting

variable {F : Type*} [Field F]

/-- The infinity type with exponent `1` at the chosen embedding `v.embedding` of every
infinite place `v` and `0` at every other complex embedding. -/
def chosenEmbeddingType : InfinityType F :=
  open Classical in
  fun σ ↦ if (InfinitePlace.mk σ).embedding = σ then 1 else 0

theorem chosenEmbeddingType_embedding (v : InfinitePlace F) :
    chosenEmbeddingType v.embedding = 1 := by
  classical
  simp [chosenEmbeddingType, InfinitePlace.mk_embedding]

theorem chosenEmbeddingType_conjugate_embedding [IsTotallyComplex F] (v : InfinitePlace F) :
    chosenEmbeddingType (ComplexEmbedding.conjugate v.embedding) = 0 := by
  classical
  have hne : v.embedding ≠ ComplexEmbedding.conjugate v.embedding := fun h ↦
    IsTotallyComplex.complexEmbedding_not_isReal v.embedding
      (ComplexEmbedding.isReal_iff.mpr h.symm)
  simp only [chosenEmbeddingType, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding,
    hne, ite_false]

/-- On a totally complex field the type is pure of weight one: exactly one embedding of
every conjugate pair is the chosen embedding of its place. -/
theorem chosenEmbeddingType_isPureOfWeight_one [IsTotallyComplex F] :
    (chosenEmbeddingType (F := F)).IsPureOfWeight 1 := by
  intro σ
  obtain ⟨v, rfl | rfl⟩ : ∃ v : InfinitePlace F,
      σ = v.embedding ∨ σ = ComplexEmbedding.conjugate v.embedding := by
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · exact ⟨InfinitePlace.mk σ, Or.inl h.symm⟩
    · refine ⟨InfinitePlace.mk σ, Or.inr ?_⟩
      rw [h, ComplexEmbedding.involutive_conjugate F σ]
  · rw [chosenEmbeddingType_embedding, chosenEmbeddingType_conjugate_embedding]
    norm_num
  · rw [ComplexEmbedding.involutive_conjugate F v.embedding, chosenEmbeddingType_embedding,
      chosenEmbeddingType_conjugate_embedding]
    norm_num

end HenniartTwisting

open HenniartTwisting in
/-- Henniart 2001, §5.12: every CM field has a twisting character. The character is the
weight-one conjugate-inverse character of `cmHalfWeightCharacter` for
`chosenEmbeddingType`; its component at every infinite place is `z ↦ z / |z|`. -/
theorem henniartTwistingCharacter : HenniartTwistingCharacterStatement := by
  intro F _ _ _
  obtain ⟨φ, hφc, hφInf, -⟩ := cmHalfWeightCharacter F chosenEmbeddingType
    chosenEmbeddingType_isPureOfWeight_one ∅ (Finset.disjoint_empty_left _)
  refine ⟨φ, hφc, fun v ↦ ⟨1, Or.inl rfl, fun x ↦ ?_⟩⟩
  have hx := hφInf (HarrisDatum.single v x)
  rw [HarrisDatum.norm_coordinate_single, HarrisDatum.toCharacter_single,
    chosenEmbeddingType_embedding, chosenEmbeddingType_conjugate_embedding,
    ← HarrisDatum.infiniteComponent_eq_atInfinity, zpow_one, zpow_zero, mul_one] at hx
  have hne : ((‖extensionEmbedding v (x : InfiniteCompletion F v)‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr x.ne_zero))
  rw [zpow_one, eq_div_iff hne, hx]

end Langlands.Global.Harris
