import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-!
# Cocycle identities for restricted normalized families

When the normalized presentations admit restriction to one parameter space,
the restricted presentations obey the cocycle identity after denominators
are cleared. At a point where the three restricted families are holomorphic,
their values therefore compose.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

namespace RationalFamily

variable {T : F.TopologicalData} {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {B₁ B₂ B₃ : BlockShape N}
  {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂} {π₃ : Blocks.{uF, uV} T B₃}
  {θ₁ : (ι → ℂ) → Fin B₁.length → ℂ} {θ₂ : (ι → ℂ) → Fin B₂.length → ℂ}
  {θ₃ : (ι → ℂ) → Fin B₃.length → ℂ}
  {P₁ : RationalFamily π₁ π₂ θ₁ θ₂} {P₂ : RationalFamily π₂ π₃ θ₂ θ₃}
  {P₃ : RationalFamily π₁ π₃ θ₁ θ₃}

/-- Continuation of a cleared composition identity for families on the same parameter space. -/
theorem cleared_comp_of_eqOn_open (P₁ : RationalFamily π₁ π₂ θ₁ θ₂)
    (P₂ : RationalFamily π₂ π₃ θ₂ θ₃) (P₃ : RationalFamily π₁ π₃ θ₁ θ₃)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (heq : ∀ t ∈ U, P₃.denAt t • (P₂.num t).comp (P₁.num t) =
      (P₁.denAt t * P₂.denAt t) • P₃.num t) (s : ι → ℂ) :
    P₃.denAt s • (P₂.num s).comp (P₁.num s) = (P₁.denAt s * P₂.denAt s) • P₃.num s := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (θ₃ s)
  let v := compactRestriction f
  let diff (t : ι → ℂ) : CompactChart T B₃ π₃ :=
    P₃.denAt t • P₂.chartNumerator (parameterPoint T t) (P₁.chartNumerator (parameterPoint T t) v) -
      (P₁.denAt t * P₂.denAt t) • P₃.chartNumerator (parameterPoint T t) v
  have hcomp : IsEntireFamily (fun t =>
      P₂.chartNumerator (parameterPoint T t) (P₁.chartNumerator (parameterPoint T t) v)) :=
    P₂.isEntireFamily_chartNumerator_comp (ContinuousLinearMap.id ℂ (ι → ℂ))
      (P₁.isEntireFamily_chartNumerator v)
  have hdiff : IsEntireFamily diff :=
    (hcomp.smul (isEntire_regularEval T P₃.den)).sub
      ((P₃.isEntireFamily_chartNumerator v).smul
        ((isEntire_regularEval T P₁.den).mul (isEntire_regularEval T P₂.den)))
  have hchart (t : ι → ℂ) (z : induced T B₁ π₁ (θ₁ t)) (hz : compactRestriction z = v) :
      diff t = compactRestriction ((P₃.denAt t • (P₂.num t).comp (P₁.num t)) z) -
        compactRestriction (((P₁.denAt t * P₂.denAt t) • P₃.num t) z) := by
    rw [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.comp_apply, map_smul, map_smul, P₂.chart, P₁.chart,
      P₃.chart, hz]
  have hzero (t : ι → ℂ) (ht : t ∈ U) : diff t = 0 := by
    rw [hchart t (extendParameter f (θ₁ t)) (compactRestriction_extendParameter f _),
      heq t ht, sub_self]
  exact sub_eq_zero.mp ((hchart s f rfl).symm.trans (hdiff.eq_zero_of_eqOn_open hU hne hzero s))

/-- At a regular point the numerator is the denominator times the value. -/
theorem num_eq_smul_value (P : RationalFamily π₁ π₂ θ₁ θ₂) {s : ι → ℂ} (h : P.IsRegularAt s) :
    P.num s = P.denAt s • P.value s := by
  rw [value, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- If the original presentation is regular at the image of the parameter,
the restricted numerator is its denominator times the original value. -/
theorem num_eq_smul_value_of_isRestrictionOf {L : (κ → ℂ) → ι → ℂ}
    {R : RationalFamily π₁ π₂ (fun t => θ₁ (L t)) (fun t => θ₂ (L t))}
    (hR : IsRestrictionOf L P₁ R) {s : κ → ℂ} (hs : P₁.IsRegularAt (L s)) :
    R.num s = R.denAt s • P₁.value (L s) := by
  rw [value, smul_smul, mul_comm, ← smul_smul, ← hR.2.2 s, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Specialized values obey a cleared composition identity when all three denominators
are nonzero at the point. -/
theorem value_comp_of_cleared {s : ι → ℂ}
    (h₁ : P₁.IsRegularAt s) (h₂ : P₂.IsRegularAt s) (h₃ : P₃.IsRegularAt s)
    (h : P₃.denAt s • (P₂.num s).comp (P₁.num s) = (P₁.denAt s * P₂.denAt s) • P₃.num s) :
    (P₂.value s).comp (P₁.value s) = P₃.value s := by
  rw [P₁.num_eq_smul_value h₁, P₂.num_eq_smul_value h₂, P₃.num_eq_smul_value h₃] at h
  simp only [Representation.IntertwiningMap.smul_comp, Representation.IntertwiningMap.comp_smul,
    smul_smul] at h
  have hcoeff : P₃.denAt s * (P₁.denAt s * P₂.denAt s) =
      (P₁.denAt s * P₂.denAt s) * P₃.denAt s := by ring
  rw [hcoeff] at h
  have hne := mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  have h' := congrArg (fun A => ((P₁.denAt s * P₂.denAt s) * P₃.denAt s)⁻¹ • A) h
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using h'

private theorem cleared_comp_of_num_eq {s : ι → ℂ}
    {A₁ : InducedMap T B₁ π₁ (θ₁ s) π₂ (θ₂ s)}
    {A₂ : InducedMap T B₂ π₂ (θ₂ s) π₃ (θ₃ s)}
    {A₃ : InducedMap T B₁ π₁ (θ₁ s) π₃ (θ₃ s)}
    (h₁ : P₁.num s = P₁.denAt s • A₁)
    (h₂ : P₂.num s = P₂.denAt s • A₂)
    (h₃ : P₃.num s = P₃.denAt s • A₃) (hcomp : A₂.comp A₁ = A₃) :
    P₃.denAt s • (P₂.num s).comp (P₁.num s) = (P₁.denAt s * P₂.denAt s) • P₃.num s := by
  rw [h₁, h₂, h₃]
  simp only [Representation.IntertwiningMap.smul_comp, Representation.IntertwiningMap.comp_smul,
    smul_smul, hcomp, mul_comm (P₃.denAt s)]

end RationalFamily

set_option maxHeartbeats 800000 in
/-- The normalized cocycle identity descends to any restrictions
whose pulled-back original denominators are nonzero on dense loci. -/
theorem restrictedCocycle (hC : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (σ τ : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (θ : (ι → ℂ) → Fin B.length → ℂ)
    (R₁ : RationalFamily π (permutedBlocks σ π) θ (fun t => permutedParameter σ (θ t)))
    (R₂ : RationalFamily (permutedBlocks σ π) (permutedBlocks (τ * σ) π)
      (fun t => permutedParameter σ (θ t)) (fun t => permutedParameter (τ * σ) (θ t)))
    (R₃ : RationalFamily π (permutedBlocks (τ * σ) π) θ (fun t => permutedParameter (τ * σ) (θ t)))
    (h₁ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ R₁)
    (h₂ : IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := permutedShape B σ) τ (permutedBlocks σ π))
        (fun t => permutedParameter σ (θ t)) R₂)
    (h₃ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (τ * σ) π) θ R₃)
    (s : ι → ℂ) :
    R₃.denAt s • (R₂.num s).comp (R₁.num s) = (R₁.denAt s * R₂.denAt s) • R₃.num s := by
  obtain ⟨P₁, hP₁, hr₁⟩ := h₁
  obtain ⟨P₂, hP₂, hr₂⟩ := h₂
  obtain ⟨P₃, hP₃, hr₃⟩ := h₃
  have hU₁ : IsOpen {t | P₁.IsRegularAt (θ t)} ∧ Dense {t | P₁.IsRegularAt (θ t)} :=
    ⟨((isEntire_regularEval _ P₁.den).isOpen_ne_zero).preimage hr₁.1, hr₁.2.1⟩
  have hU₂ : IsOpen {t | P₂.IsRegularAt (permutedParameter σ (θ t))} ∧
      Dense {t | P₂.IsRegularAt (permutedParameter σ (θ t))} :=
    ⟨((isEntire_regularEval _ P₂.den).isOpen_ne_zero).preimage hr₂.1, hr₂.2.1⟩
  have hU₃ : IsOpen {t | P₃.IsRegularAt (θ t)} ∧ Dense {t | P₃.IsRegularAt (θ t)} :=
    ⟨((isEntire_regularEval _ P₃.den).isOpen_ne_zero).preimage hr₃.1, hr₃.2.1⟩
  have hU := isOpen_dense_inter (isOpen_dense_inter hU₁ hU₂) hU₃
  apply RationalFamily.cleared_comp_of_eqOn_open R₁ R₂ R₃ hU.1 hU.2.nonempty _ s
  rintro t ⟨⟨ht₁, ht₂⟩, ht₃⟩
  change P₁.IsRegularAt (θ t) at ht₁
  change P₂.IsRegularAt (permutedParameter σ (θ t)) at ht₂
  change P₃.IsRegularAt (θ t) at ht₃
  have hc := hC p F ψ ν N B π hπ σ τ P₁ P₂ P₃ hP₁ hP₂ hP₃ (θ t)
  have hv := value_comp_of_cleared ht₁ ht₂ ht₃ hc
  -- Use the same target block family on both sides of the composition.
  change RationalFamily π (permutedBlocks σ π) (fun s => s) (permutedParameter σ) at P₁
  change RationalFamily (permutedBlocks σ π) (permutedBlocks (τ * σ) π) (fun s => s)
    (permutedParameter τ) at P₂
  change RationalFamily π (permutedBlocks (τ * σ) π) (fun s => s) (permutedParameter (τ * σ)) at P₃
  have hn₁ := RationalFamily.num_eq_smul_value_of_isRestrictionOf
    (P₁ := P₁) (R := R₁) hr₁ (s := t) ht₁
  have hn₂ := RationalFamily.num_eq_smul_value_of_isRestrictionOf
    (P₁ := P₂) (R := R₂) hr₂ (s := t) ht₂
  have hn₃ := RationalFamily.num_eq_smul_value_of_isRestrictionOf
    (P₁ := P₃) (R := R₃) hr₃ (s := t) ht₃
  exact RationalFamily.cleared_comp_of_num_eq
    (B₂ := permutedShape B σ) (B₃ := permutedShape B (τ * σ))
    (π₃ := permutedBlocks (τ * σ) π) (θ₃ := fun t => permutedParameter (τ * σ) (θ t))
    (P₁ := R₁) (P₂ := R₂) (P₃ := R₃) (s := t)
    (A₁ := P₁.value (θ t)) (A₂ := P₂.value (permutedParameter σ (θ t)))
    (A₃ := P₃.value (θ t)) hn₁ hn₂ hn₃ hv

set_option maxHeartbeats 600000 in
/-- Any three regular values of the restricted normalized families compose. -/
theorem restrictedCocycle_value (hC : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (σ τ : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (θ : (ι → ℂ) → Fin B.length → ℂ) (s : ι → ℂ)
    (A₁ : InducedMap F.canonicalTopologicalData B π (θ s)
      (permutedBlocks σ π) (permutedParameter σ (θ s)))
    (A₂ : InducedMap F.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) (permutedParameter σ (θ s))
      (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) (θ s)))
    (A₃ : InducedMap F.canonicalTopologicalData B π (θ s)
      (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) (θ s))) :
    let H₁ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ
    let H₂ : RationalFamily (permutedBlocks σ π) (permutedBlocks (τ * σ) π)
        (fun t => permutedParameter σ (θ t)) (fun t => permutedParameter (τ * σ) (θ t)) → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B σ) τ (permutedBlocks σ π)) (fun t => permutedParameter σ (θ t))
    let H₃ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (τ * σ) π) θ
    IsValueAt H₁ s A₁ → IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ → A₂.comp A₁ = A₃ := by
  intro H₁ H₂ H₃ h₁ h₂ h₃
  obtain ⟨R₁, hR₁, hreg₁, rfl⟩ := h₁
  obtain ⟨R₂, hR₂, hreg₂, rfl⟩ := h₂
  obtain ⟨R₃, hR₃, hreg₃, rfl⟩ := h₃
  have hc := restrictedCocycle hC ψ ν π hπ σ τ θ R₁ R₂ R₃ hR₁ hR₂ hR₃ s
  exact RationalFamily.value_comp_of_cleared hreg₁ hreg₂ hreg₃ hc

end Langlands.NormalizedIntertwining
