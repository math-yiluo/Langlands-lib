import Langlands.Representation.NormalizedIntertwining.AdjacentSliceComparison
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentBridge

/-! # The adjacent composition on a one-parameter slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {i j : Fin B.length} {π : Blocks.{uF, uV} T B}

namespace RationalFamily

variable (P : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
  (permutedParameter (Equiv.swap i j)))

/-- Two regular values of an adjacent intertwiner with the same active parameter
have the same action on compact restrictions when the active slice is regular. -/
theorem compactRestriction_value_eq_of_adjacentDifference_eq [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : i.val + 1 = j.val) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P)
    {s t : Fin B.length → ℂ} (hst : adjacentDifference i j s = adjacentDifference i j t)
    (hs : P.IsRegularAt s) (ht : P.IsRegularAt t)
    (hu : P.IsRegularAt (adjacentSlice i (adjacentDifference i j s)))
    {f : induced T B π s} {g : induced T B π t}
    (hfg : compactRestriction f = compactRestriction g) :
    compactRestriction (P.value s f) = compactRestriction (P.value t g) := by
  let u := adjacentSlice i (adjacentDifference i j s)
  let x := compactRestriction f
  let A (v : Fin B.length → ℂ) := P.chartNumerator (parameterPoint T v) x
  have hs' : P.denAt u • A s = P.denAt s • A u :=
    P.adjacentSlice_cleared hBorel hij.symm hP f s
  have ht' : P.denAt u • A t = P.denAt t • A u := by
    rw [show u = adjacentSlice i (adjacentDifference i j t) from congrArg (adjacentSlice i) hst]
    exact P.adjacentSlice_cleared hBorel hij.symm hP f t
  rw [P.compactRestriction_value hs, P.compactRestriction_value ht, ← hfg]
  change (P.denAt s)⁻¹ • A s = (P.denAt t)⁻¹ • A t
  apply smul_right_injective _ hu
  change P.denAt u • ((P.denAt s)⁻¹ • A s) = P.denAt u • ((P.denAt t)⁻¹ • A t)
  rw [smul_comm (P.denAt u) (P.denAt s)⁻¹, smul_comm (P.denAt u) (P.denAt t)⁻¹,
    hs', ht', inv_smul_smul₀ hs, inv_smul_smul₀ ht]

end RationalFamily

/-- A linear family reaching every active parameter meets the regular locus
of an adjacent presentation on a dense open set. -/
private theorem isOpen_dense_regular_along_adjacent [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} {ι : Type} [Fintype ι]
    (P : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j)))
    (hij : i.val + 1 = j.val) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P)
    (L : (ι → ℂ) →L[ℂ] (Fin B.length → ℂ))
    (hL : Function.Surjective fun z => L z i - L z j) :
    IsOpen {z | P.IsRegularAt (L z)} ∧ Dense {z | P.IsRegularAt (L z)} := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨z, hz⟩ := hL ((a + 1 : ℝ) : ℂ)
  have he := (isEntire_regularEval T P.den).comp_clm L
  refine ⟨he.isOpen_ne_zero, he.dense_ne_zero ⟨z, (ha (L z) ?_).1⟩⟩
  intro ab hab
  rw [permutationInversions_adjacent B hij] at hab
  obtain rfl := Finset.mem_singleton.mp hab
  change a < (L z i - L z j).re
  change L z i - L z j = _ at hz
  rw [hz, Complex.ofReal_re]
  linarith

private def adjacentSliceCLM (i : Fin B.length) :
    (Unit → ℂ) →L[ℂ] (Fin B.length → ℂ) :=
  ContinuousLinearMap.pi fun a => if a = i then ContinuousLinearMap.proj () else 0

private theorem adjacentSliceCLM_apply (i : Fin B.length) (z : Unit → ℂ) :
    adjacentSliceCLM i z = adjacentSlice i z := by
  funext a
  by_cases h : a = i <;> simp [adjacentSliceCLM, adjacentSlice, h]

private theorem adjacentDifference_swap (s : Fin B.length → ℂ) :
    adjacentDifference i j (permutedParameter (B := B) (Equiv.swap i j) s) =
      -adjacentDifference i j s := by
  funext a
  simp only [adjacentDifference, permutedParameter, Equiv.Perm.inv_def, Equiv.symm_swap,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Pi.neg_apply, neg_sub]

set_option maxHeartbeats 2000000 in
/-- An adjacent composition tested on a linear slice extends to an open set
of all parameters by comparing the compact restrictions of both operators. -/
theorem adjacentScalar_of_sliceScalar [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : i.val + 1 = j.val)
    (M₁ : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j)))
    (M₂ : RationalFamily (permutedBlocks (Equiv.swap i j) π)
      (permutedBlocks (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)
        (permutedBlocks (Equiv.swap i j) π)) id
      (permutedParameter (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)))
    (hM₁ : IsUnnormalizedPresentation μ (Equiv.swap i j) π M₁)
    (hM₂ : IsUnnormalizedPresentation (B := permutedShape B (Equiv.swap i j))
      μ (Equiv.swap i j) (permutedBlocks (Equiv.swap i j) π) M₂)
    (L : (Unit → ℂ) →L[ℂ] (Fin B.length → ℂ))
    (hL : ∀ z, adjacentDifference i j (L z) = z)
    (c : (Unit → ℂ) → ℂ)
    {U : Set (Unit → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hc : ∀ z ∈ U, M₁.IsRegularAt (L z) →
      M₂.IsRegularAt (permutedParameter (B := B) (Equiv.swap i j) (L z)) →
      OppositeCompositionIsScalar π (Equiv.swap i j) (Equiv.swap_mul_self i j) M₁ M₂ (L z) (c z)) :
    ∃ V : Set (Fin B.length → ℂ), IsOpen V ∧ V.Nonempty ∧
      ∀ s ∈ V, M₁.IsRegularAt s →
        M₂.IsRegularAt (permutedParameter (B := B) (Equiv.swap i j) s) →
        OppositeCompositionIsScalar π (Equiv.swap i j) (Equiv.swap_mul_self i j) M₁ M₂ s
          (c (adjacentDifference i j s)) := by
  let σ := Equiv.swap i j
  let Δ := adjacentDifference i j
  let C := adjacentSliceCLM i
  let L' := (permutedParameterCLM (B := B) σ).comp L
  have hL' (z : Unit → ℂ) : Δ (L' z) = -z :=
    (adjacentDifference_swap (L z)).trans (congrArg Neg.neg (hL z))
  have hijne : i ≠ j := by
    rintro rfl
    omega
  have hC (z : Unit → ℂ) : Δ (C z) = z := by
    rw [show C z = adjacentSlice i z from adjacentSliceCLM_apply i z]
    exact adjacentDifference_slice hijne z
  have hnegC (z : Unit → ℂ) : (-C) z = C (-z) := (map_neg C z).symm
  have hC' (z : Unit → ℂ) : Δ ((-C) z) = -z :=
    (congrArg Δ (hnegC z)).trans (hC (-z))
  have hLreg := isOpen_dense_regular_along_adjacent M₁ hij hM₁ L
    (fun w => ⟨fun _ => w, congrFun (hL _) ()⟩)
  have hLreg' := isOpen_dense_regular_along_adjacent M₂ hij hM₂ L'
    (fun w => ⟨fun _ => -w, by
      simpa only [Δ, adjacentDifference, Pi.neg_apply, neg_neg] using congrFun (hL' (fun _ => -w)) ()⟩)
  have hCreg := isOpen_dense_regular_along_adjacent M₁ hij hM₁ C
    (fun w => ⟨fun _ => w, congrFun (hC _) ()⟩)
  have hCreg' := isOpen_dense_regular_along_adjacent M₂ hij hM₂ (-C)
    (fun w => ⟨fun _ => -w, (congrFun (hC' (fun _ => -w)) ()).trans (neg_neg w)⟩)
  have hreg := isOpen_dense_inter (isOpen_dense_inter hLreg hLreg')
    (isOpen_dense_inter hCreg hCreg')
  have hΔc : Continuous Δ :=
    continuous_pi fun _ => (continuous_apply i).sub (continuous_apply j)
  obtain ⟨z₀, hz₀⟩ := hreg.2.inter_open_nonempty U hU hne
  refine ⟨Δ ⁻¹' (U ∩ _), (hU.inter hreg.1).preimage hΔc, ⟨L z₀, ?_⟩, ?_⟩
  · change Δ (L z₀) ∈ U ∩ _
    exact Eq.mpr (congrArg (fun z => z ∈ U ∩ _) (hL z₀)) hz₀
  intro s hs hm₁ hm₂
  let z := Δ s
  let u := L z
  let S := permutedParameter (B := B) σ
  obtain ⟨hzU, ⟨hu₁, hu₂⟩, hs₁, hs₂⟩ := hs
  have hu₁' : M₁.IsRegularAt (adjacentSlice i z) :=
    (adjacentSliceCLM_apply i z) ▸ hs₁
  have hu₂' : M₂.IsRegularAt (adjacentSlice i (Δ (S s))) := by
    have hswap : Δ (S s) = -z := adjacentDifference_swap s
    have he := (hnegC z).trans ((adjacentSliceCLM_apply i (-z)).trans
      (congrArg (adjacentSlice i) hswap.symm))
    exact he ▸ hs₂
  have hS : Δ (S s) = Δ (S u) :=
    (adjacentDifference_swap s).trans (hL' z).symm
  apply oppositeCompositionIsScalar_iff.mpr
  intro f k
  let f' := extendParameter f u
  have hf : compactRestriction f = compactRestriction f' := (compactRestriction_extendParameter f u).symm
  have h₁ := M₁.compactRestriction_value_eq_of_adjacentDifference_eq hBorel hij hM₁
    (hL z).symm hm₁ hu₁ hu₁' hf
  have h₂ := M₂.compactRestriction_value_eq_of_adjacentDifference_eq hBorel hij hM₂
    hS hm₂ hu₂ hu₂' h₁
  have hcomp := oppositeCompositionIsScalar_iff.mp (hc z hzU hu₁ hu₂) f' k
  exact (congrArg (fun w => c z • w k) h₂).trans
    (hcomp.trans (congrArg (fun w => tensorReindex (permutedBlocks σ π) σ
      (tensorReindex π σ (w k))) hf.symm))

end Langlands.NormalizedIntertwining
