import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction

/-! # Restriction of the normalized cocycle -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem restriction_num_eq_smul_value
    {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
    {ι κ : Type} [Fintype ι] [Fintype κ] {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    {θ₀ : (κ → ℂ) → ι → ℂ} {P : MeromorphicFamily π π' θ θ'}
    {Q : MeromorphicFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t))}
    (h : IsRestrictionOf θ₀ P Q) {t : κ → ℂ} (ht : P.den (θ₀ t) ≠ 0) :
    (Q.num t).1 = Q.den t • (P.value (θ₀ t)).1 := by
  have he := congrArg Subtype.val (h.2.2 t)
  change P.den (θ₀ t) • (Q.num t).1 = Q.den t • (P.num (θ₀ t)).1 at he
  change _ = Q.den t • ((P.den (θ₀ t))⁻¹ • (P.num (θ₀ t)).1)
  rw [smul_comm (Q.den t) (P.den (θ₀ t))⁻¹, ← he, inv_smul_smul₀ ht]

set_option backward.isDefEq.respectTransparency false in
/-- The full cocycle gives the cleared cocycle on every continuous restriction with
dense regular loci for the original presentations. -/
theorem restrictedCocycleFor_of_normalizedCocycle {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hcoc : NormalizedCocycleFor F S) : RestrictedCocycleFor F S := by
  intro a N B π hπ σ σ' κ _ θ₀ Q₁ Q₂ Q₃ h₁ h₂ h₃
  obtain ⟨P₁, hP₁, hr₁⟩ := h₁
  obtain ⟨P₂, hP₂, hr₂⟩ := h₂
  obtain ⟨P₃, hP₃, hr₃⟩ := h₃
  let D₁ := {u | P₁.den (θ₀ u) ≠ 0}
  let D₂ := {u | P₂.den (permutedParameter σ (θ₀ u)) ≠ 0}
  let D₃ := {u | P₃.den (θ₀ u) ≠ 0}
  have ho₁ : IsOpen D₁ := isOpen_ne_fun (P₁.den_differentiable.continuous.comp hr₁.1)
    continuous_const
  have ho₂ : IsOpen D₂ := isOpen_ne_fun (P₂.den_differentiable.continuous.comp hr₂.1)
    continuous_const
  have hd : Dense ((D₁ ∩ D₂) ∩ D₃) :=
    (hr₁.2.1.inter_of_isOpen_left hr₂.2.1 ho₁).inter_of_isOpen_left hr₃.2.1 (ho₁.inter ho₂)
  have hC (u : κ → ℂ) (hu : u ∈ (D₁ ∩ D₂) ∩ D₃) :
      Q₃.den u • (Q₂.num u).1.comp (Q₁.num u).1 =
        (Q₁.den u * Q₂.den u) • (Q₃.num u).1 := by
    have hv := normalizedValue_comp hcoc hπ σ σ' (θ₀ u)
      ⟨P₁, hP₁, hu.1.1, rfl⟩ ⟨P₂, hP₂, hu.1.2, rfl⟩ ⟨P₃, hP₃, hu.2, rfl⟩
    rw [restriction_num_eq_smul_value hr₁ hu.1.1, restriction_num_eq_smul_value hr₂ hu.1.2,
      restriction_num_eq_smul_value hr₃ hu.2]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, ← hv, smul_smul]
    congr 1
    ring
  intro t
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (π := permutedBlocks (σ' * σ) π) _
  funext k m
  let lhs (u : κ → ℂ) := Q₃.den u * Q₂.chartNumerator u (Q₁.chartNumerator u (compactRestriction f)) k m
  let rhs (u : κ → ℂ) := (Q₁.den u * Q₂.den u) * Q₃.chartNumerator u (compactRestriction f) k m
  have hlhs : Continuous lhs := Q₃.den_differentiable.continuous.mul
    (Q₁.differentiable_comp_chartNumerator B Q₂ (fun i => (hπ (σ.symm i)).2)
      differentiable_id f k m).continuous
  have hrhs : Continuous rhs :=
    (Q₁.den_differentiable.continuous.mul Q₂.den_differentiable.continuous).mul
      (Q₃.chartNumerator_differentiable (compactRestriction f) k m).continuous
  have hchart_lhs (u : κ → ℂ) (g : inducedKFinite π (θ₀ u)) :
      compactRestriction ((Q₃.den u • (Q₂.num u).1.comp (Q₁.num u).1) g) k m =
        Q₃.den u * Q₂.chartNumerator u (Q₁.chartNumerator u (compactRestriction g)) k m := by
    change compactRestriction (Q₃.den u • (Q₂.num u).1 ((Q₁.num u).1 g)) k m = _
    rw [map_smul, Q₂.chart u]
    erw [Q₁.chart u g]
    rfl
  have hchart_rhs (u : κ → ℂ) (g : inducedKFinite π (θ₀ u)) :
      compactRestriction (((Q₁.den u * Q₂.den u) • (Q₃.num u).1) g) k m =
        (Q₁.den u * Q₂.den u) * Q₃.chartNumerator u (compactRestriction g) k m := by
    change compactRestriction ((Q₁.den u * Q₂.den u) • (Q₃.num u).1 g) k m = _
    rw [map_smul, Q₃.chart u]
    rfl
  have he : Set.EqOn lhs rhs ((D₁ ∩ D₂) ∩ D₃) := by
    intro u hu
    let g := changeExponents B π (θ₀ t) (θ₀ u) f
    have h := LinearMap.congr_fun (hC u hu) g
    have hkm := congrArg (fun g => compactRestriction g k m) h
    have hchart := (hchart_lhs u g).symm.trans (hkm.trans (hchart_rhs u g))
    have hφ : compactRestriction g = compactRestriction f :=
      compactRestriction_changeExponents B π (θ₀ t) (θ₀ u) f
    have hl := congrArg (fun φ => Q₃.den u * Q₂.chartNumerator u (Q₁.chartNumerator u φ) k m) hφ
    have hr := congrArg (fun φ => (Q₁.den u * Q₂.den u) * Q₃.chartNumerator u φ k m) hφ
    exact hl.symm.trans (hchart.trans hr)
  have h := congrFun (Continuous.ext_on hd hlhs hrhs he) t
  exact (hchart_lhs t f).trans (h.trans (hchart_rhs t f).symm)

/-- The full normalized cocycle implies the restricted cocycle over both archimedean fields. -/
def RestrictedCocycleReduction : Prop :=
  NormalizedCocycleStatement → RestrictedCocycleStatement

/-- Apply compact-picture continuation over the real and complex fields. -/
theorem restrictedCocycle_of_normalizedCocycle : RestrictedCocycleReduction :=
  fun h => ⟨restrictedCocycleFor_of_normalizedCocycle h.1, restrictedCocycleFor_of_normalizedCocycle h.2⟩

end Langlands.NormalizedIntertwining.Archimedean
