import Langlands.Covering.KazhdanPatterson.KPTraceSourceCharacters
import Langlands.Covering.KazhdanPatterson.KPTraceTensorCharacters

/-! # Place characters on scalar lifts at the infinite places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global KTheory NumberField IsDedekindDomain
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

/-- The scalar lift at an infinite place `v`: the section value at the scalar matrix `a ^ n`
for the local Bruhat cocycle, read in the local cover at `v`. Its image under the local
embedding is the element `kpScalarPowerAtPlace` at `v`. -/
abbrev kpInfiniteScalarLift (v : NumberField.InfinitePlace K)
    (a : (placeCompletion K (.inr v))ˣ) : (C.datum.localCocycle (.inr v)).Extension :=
  (WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv hζ c C.hc C.ρ C.hJ C.s C.hs (.inr v)).symm
    (scalarPowerLift (WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ (.inr v)) n a)

theorem kpScalarPowerAtPlace_infinite (v : NumberField.InfinitePlace K)
    (a : (placeCompletion K (.inr v))ˣ) :
    kpScalarPowerAtPlace hζ c C.hc C.ρ C.hJ C.s C.hs (.inr v) a =
      C.datum.localEmbedding (.inr v) (C.kpInfiniteScalarLift v a) :=
  rfl

variable [∀ w, TopologicalSpace (C.datum.localCocycle w).Extension]

/-- For compatible characters restricted to the places, the local cover character `η` at an
infinite place `v` takes the value `ξ (a · 1)` on the scalar lift of `a`: both equal the value of
the idele class character at `a` placed at `v`. -/
theorem PlaceCharacters.infiniteScalarLift
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
    {ξ : ∀ w : KTheory.NumberFieldPlace K,
      Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)) →* ℂˣ}
    {η : ∀ w : KTheory.NumberFieldPlace K,
      Subgroup.center (C.datum.localCocycle w).Extension →* ℂˣ}
    (hP : C.PlaceCharacters χ Ω ξ η)
    (hc : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (v : NumberField.InfinitePlace K) (a : (placeCompletion K (.inr v))ˣ) :
    ∃ hz : C.kpInfiniteScalarLift v a ∈ Subgroup.center (C.datum.localCocycle (.inr v)).Extension,
      η (.inr v) ⟨_, hz⟩ = ξ (.inr v) (scalarCenterContinuousEquiv (Nat.succ_pos r) a) := by
  obtain ⟨hz, hΩ⟩ := hc.2.2.2.2.2 (.inr v) a
  have hm : C.kpInfiniteScalarLift v a ∈ Subgroup.center (C.datum.localCocycle (.inr v)).Extension :=
    Subgroup.mem_center_iff.mpr fun y => C.datum.localEmbedding_injective (.inr v) (by
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp hz _)
  refine ⟨hm, ?_⟩
  rw [hP.2, hP.1, ← hΩ]
  exact congrArg Ω (Subtype.ext (C.datum.kpTrace_single_val (.inr v) ⟨_, hm⟩))

end KPTraceCoverData
end Langlands.KazhdanPatterson
