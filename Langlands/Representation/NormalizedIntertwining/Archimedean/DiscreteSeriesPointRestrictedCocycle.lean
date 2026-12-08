import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle

/-!
# Restriction of the normalized cocycle

The normalized composition law on ambient parameters descends to
meromorphic presentations along a parameter map by continuation on the
compact charts.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem MeromorphicFamily.num_eq_den_smul_of_restriction
    {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N} {ι κ : Type} [Fintype ι] [Fintype κ]
    {π : Blocks F B} {π' : Blocks F B'} {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    {u : (κ → ℂ) → ι → ℂ} {P : MeromorphicFamily π π' θ θ'}
    {Q : MeromorphicFamily π π' (fun s => θ (u s)) (fun s => θ' (u s))}
    (h : IsRestrictionOf u P Q) {s : κ → ℂ} (hs : P.IsRegularAt (u s)) :
    Q.num s = Q.den s • P.value (u s) := by
  have hd : P.den (u s) ≠ 0 := hs
  apply smul_right_injective _ hd
  change P.den (u s) • Q.num s = P.den (u s) • (Q.den s • ((P.den (u s))⁻¹ • P.num (u s)))
  rw [smul_comm (P.den (u s)) (Q.den s), smul_inv_smul₀ hd]
  exact h.2.2 s

set_option maxHeartbeats 4800000 in
/-- The ambient normalized cocycle implies the cleared cocycle on every
restriction whose ambient denominators remain nonzero on dense sets. -/
theorem restrictedCocycleFor_of_normalized {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hC : NormalizedCocycleFor F S) : RestrictedCocycleFor F S := by
  intro a N B π hπ σ τ κ _ θ Q₁ Q₂ Q₃ h₁ h₂ h₃ s
  obtain ⟨P₁, hP₁, hr₁⟩ := h₁
  obtain ⟨P₂, hP₂, hr₂⟩ := h₂
  obtain ⟨P₃, hP₃, hr₃⟩ := h₃
  let V₁ := {t | P₁.den (θ t) ≠ 0}
  let V₂ := {t | P₂.den (permutedParameter σ (θ t)) ≠ 0}
  let V₃ := {t | P₃.den (θ t) ≠ 0}
  let V := (V₁ ∩ V₂) ∩ V₃
  have ho₁ : IsOpen V₁ := isOpen_ne_fun (P₁.den_differentiable.continuous.comp hr₁.1) continuous_const
  have ho₂ : IsOpen V₂ := isOpen_ne_fun (P₂.den_differentiable.continuous.comp hr₂.1) continuous_const
  have hd : Dense V := (hr₁.2.1.inter_of_isOpen_left hr₂.2.1 ho₁).inter_of_isOpen_left
    hr₃.2.1 (ho₁.inter ho₂)
  have hOn (t : κ → ℂ) (ht : t ∈ V) :
      Q₃.den t • (Q₂.num t).val.comp (Q₁.num t).val = (Q₁.den t * Q₂.den t) • (Q₃.num t).val := by
    have ht₁ : P₁.IsRegularAt (θ t) := ht.1.1
    have ht₂ : P₂.IsRegularAt (permutedParameter σ (θ t)) := ht.1.2
    have ht₃ : P₃.IsRegularAt (θ t) := ht.2
    have hv : (P₂.value (permutedParameter σ (θ t))).val.comp (P₁.value (θ t)).val =
        (P₃.value (θ t)).val := by
      change ((P₂.den (permutedParameter σ (θ t)))⁻¹ • (P₂.num (permutedParameter σ (θ t))).val).comp
        ((P₁.den (θ t))⁻¹ • (P₁.num (θ t)).val) = (P₃.den (θ t))⁻¹ • (P₃.num (θ t)).val
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      exact smul_eq_of_cocycle ht₃ ht₁ ht₂
        (hC a N B π hπ σ τ P₁ P₂ P₃ hP₁ hP₂ hP₃ (θ t))
    rw [MeromorphicFamily.num_eq_den_smul_of_restriction hr₁ ht₁,
      MeromorphicFamily.num_eq_den_smul_of_restriction hr₂ ht₂,
      MeromorphicFamily.num_eq_den_smul_of_restriction hr₃ ht₃]
    change Q₃.den t • ((Q₂.den t • (P₂.value (permutedParameter σ (θ t))).val).comp
      (Q₁.den t • (P₁.value (θ t)).val)) = (Q₁.den t * Q₂.den t) • (Q₃.den t • (P₃.value (θ t)).val)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hv]
    simp only [smul_smul]
    congr 1
    ring
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (permutedParameter (τ * σ) (θ s))
  funext k b
  let L (t : κ → ℂ) := Q₃.den t *
    Q₂.chartNumerator t (Q₁.chartNumerator t (compactRestriction f)) k b
  let R (t : κ → ℂ) := (Q₁.den t * Q₂.den t) * Q₃.chartNumerator t (compactRestriction f) k b
  have hAdm (i : Fin (permutedShape B σ).length) : IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep :=
    (hπ (σ⁻¹ i)).2
  have hl : Continuous L := (Q₃.den_differentiable.mul
    (Q₁.differentiable_comp_chartNumerator B Q₂ hAdm differentiable_id f k b)).continuous
  have hr : Continuous R := ((Q₁.den_differentiable.mul Q₂.den_differentiable).mul
    (Q₃.chartNumerator_differentiable (compactRestriction f) k b)).continuous
  have he (t : κ → ℂ) (ht : t ∈ V) : L t = R t := by
    let g := changeExponents B π (θ s) (θ t) f
    have hg : compactRestriction g = compactRestriction f := compactRestriction_changeExponents B π (θ s) (θ t) f
    have h := congrArg (fun A => compactRestriction (A g)) (hOn t ht)
    change compactRestriction (Q₃.den t • ((Q₂.num t).val ((Q₁.num t).val g))) =
      compactRestriction ((Q₁.den t * Q₂.den t) • ((Q₃.num t).val g)) at h
    erw [map_smul, map_smul, Q₂.chart, Q₁.chart, Q₃.chart, hg] at h
    exact congrFun (congrFun h k) b
  have h := closure_minimal he (isClosed_eq hl hr)
  rw [hd.closure_eq] at h
  have hs : L s = R s := h (Set.mem_univ s)
  change compactRestriction (Q₃.den s • ((Q₂.num s).val ((Q₁.num s).val f))) k b =
    compactRestriction ((Q₁.den s * Q₂.den s) • ((Q₃.num s).val f)) k b
  erw [map_smul, map_smul, Q₂.chart, Q₁.chart, Q₃.chart]
  exact hs

/-- The normalized cocycle implies its parameter-restricted version over
the real and complex fields. -/
def DiscreteSeriesPointRestrictedCocycleReductionStatement : Prop :=
  NormalizedCocycleStatement → RestrictedCocycleStatement

theorem discreteSeriesPointRestrictedCocycleReduction : DiscreteSeriesPointRestrictedCocycleReductionStatement :=
  fun h => ⟨restrictedCocycleFor_of_normalized h.1, restrictedCocycleFor_of_normalized h.2⟩

end Langlands.NormalizedIntertwining.Archimedean
