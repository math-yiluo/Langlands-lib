import Langlands.Analysis.HolomorphicSystemPeriods
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Finite-dimensional spaces of continued solutions -/

noncomputable section

set_option autoImplicit false

open Set

namespace Langlands.Analysis

universe u

variable {ι E : Type u} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A solution on `U` paired with a holomorphic function on `V` agreeing
with it at every point of the overlap. Both functions are domain restrictions. -/
def holomorphicSolutionContinuations (A : ι → (ι → ℂ) → E →L[ℂ] E)
    (U V : Set (ι → ℂ)) : Submodule ℂ (restrictedHolomorphicSystemSolutions A U × (V → E)) where
  carrier := {F | (∃ H : (ι → ℂ) → E, DifferentiableOn ℂ H V ∧ (fun z : V => H z) = F.2) ∧
    ∀ z (hzU : z ∈ U) (hzV : z ∈ V), F.1.val ⟨z, hzU⟩ = F.2 ⟨z, hzV⟩}
  zero_mem' := ⟨⟨0, differentiableOn_const (c := (0 : E)), rfl⟩, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨⟨H, hH, hF⟩, hFU⟩ ⟨⟨K, hK, hG⟩, hGU⟩
    refine ⟨⟨H + K, hH.add hK, ?_⟩, fun z hzU hzV => ?_⟩
    · change (fun z : V => H z + K z) = F.2 + G.2
      rw [← hF, ← hG]
      rfl
    · change F.1.val ⟨z, hzU⟩ + G.1.val ⟨z, hzU⟩ = F.2 ⟨z, hzV⟩ + G.2 ⟨z, hzV⟩
      rw [hFU z hzU hzV, hGU z hzU hzV]
  smul_mem' := by
    rintro c F ⟨⟨H, hH, hF⟩, hFU⟩
    refine ⟨⟨c • H, hH.const_smul c, ?_⟩, fun z hzU hzV => ?_⟩
    · change (fun z : V => c • H z) = c • F.2
      rw [← hF]
      rfl
    · change c • F.1.val ⟨z, hzU⟩ = c • F.2 ⟨z, hzV⟩
      rw [hFU z hzU hzV]

variable {A : ι → (ι → ℂ) → E →L[ℂ] E} {U V : Set (ι → ℂ)}

/-- Restriction of agreeing representatives to the two domains. -/
def holomorphicSolutionContinuationOf {F H : (ι → ℂ) → E}
    (hF : F ∈ holomorphicSystemSolutions A U) (hH : DifferentiableOn ℂ H V)
    (heq : EqOn F H (U ∩ V)) : holomorphicSolutionContinuations A U V :=
  ⟨(⟨fun z => F z, ⟨F, hF, rfl⟩⟩, fun z => H z),
    ⟨⟨H, hH, rfl⟩, fun _ hzU hzV => heq ⟨hzU, hzV⟩⟩⟩

theorem finiteDimensional_holomorphicSolutionContinuations [CompleteSpace E]
    [FiniteDimensional ℂ (restrictedHolomorphicSystemSolutions A U)]
    (hU : IsOpen U) (hV : IsOpen V) (hc : IsPreconnected V) (hne : (U ∩ V).Nonempty) :
    FiniteDimensional ℂ (holomorphicSolutionContinuations A U V) := by
  let first : holomorphicSolutionContinuations A U V →ₗ[ℂ]
      restrictedHolomorphicSystemSolutions A U :=
    (LinearMap.fst ℂ _ _).comp (holomorphicSolutionContinuations A U V).subtype
  refine FiniteDimensional.of_injective first ?_
  intro F G hFG
  change F.val.1 = G.val.1 at hFG
  obtain ⟨⟨H, hH, hF⟩, hFU⟩ := F.property
  obtain ⟨⟨K, hK, hG⟩, hGU⟩ := G.property
  obtain ⟨z, hzU, hzV⟩ := hne
  have hnear : H =ᶠ[nhds z] K := by
    filter_upwards [(hU.inter hV).mem_nhds (show z ∈ U ∩ V from ⟨hzU, hzV⟩)] with w hw
    change (fun x : V => H x) ⟨w, hw.2⟩ = (fun x : V => K x) ⟨w, hw.2⟩
    rw [hF, hG, ← hFU w hw.1 hw.2, ← hGU w hw.1 hw.2, hFG]
  have hHa := SeveralComplex.analyticOnNhd_of_differentiableOn hV hH
  have hKa := SeveralComplex.analyticOnNhd_of_differentiableOn hV hK
  have heq := hHa.eqOn_of_preconnected_of_eventuallyEq hKa hc hzV hnear
  apply Subtype.ext
  refine Prod.ext hFG ?_
  rw [← hF, ← hG]
  exact funext fun w => heq w.property

/-- Precomposition of a continuation with a translation preserving the two
domains and the system on the first domain. -/
def holomorphicSolutionContinuationTranslate (d : ι → ℂ)
    (hU : MapsTo (fun z => z + d) U U)
    (hV : MapsTo (fun z => z + d) V V)
    (hA : ∀ i, EqOn (fun z => A i (z + d)) (A i) U) :
    Module.End ℂ (holomorphicSolutionContinuations A U V) where
  toFun F := ⟨(systemSolutionTranslate d hU hA F.val.1, fun z => F.val.2 ⟨z.val + d, hV z.property⟩),
    by
      obtain ⟨⟨H, hH, hF⟩, hFU⟩ := F.property
      refine ⟨⟨fun z => H (z + d), ?_, ?_⟩, fun z hzU hzV => ?_⟩
      · exact hH.comp (differentiable_id.add_const d).differentiableOn hV
      · rw [← hF]
      · rw [systemSolutionTranslate_apply]
        exact hFU (z + d) (hU hzU) (hV hzV)⟩
  map_add' F G := by
    apply Subtype.ext
    exact Prod.ext (map_add _ _ _) rfl
  map_smul' c F := by
    apply Subtype.ext
    exact Prod.ext (map_smul _ _ _) rfl

theorem holomorphicSolutionContinuationTranslate_left_apply (d : ι → ℂ)
    (hU : MapsTo (fun z => z + d) U U) (hV : MapsTo (fun z => z + d) V V)
    (hA : ∀ i, EqOn (fun z => A i (z + d)) (A i) U)
    (F : holomorphicSolutionContinuations A U V) (z : U) :
    (holomorphicSolutionContinuationTranslate d hU hV hA F).val.1.val z =
      F.val.1.val ⟨z.val + d, hU z.property⟩ :=
  systemSolutionTranslate_apply d hU hA F.val.1 z

theorem holomorphicSolutionContinuationTranslate_right_apply (d : ι → ℂ)
    (hU : MapsTo (fun z => z + d) U U) (hV : MapsTo (fun z => z + d) V V)
    (hA : ∀ i, EqOn (fun z => A i (z + d)) (A i) U)
    (F : holomorphicSolutionContinuations A U V) (z : V) :
    (holomorphicSolutionContinuationTranslate d hU hV hA F).val.2 z =
      F.val.2 ⟨z.val + d, hV z.property⟩ :=
  rfl

private theorem holomorphicSolutionContinuation_ext
    {F G : holomorphicSolutionContinuations A U V}
    (hU : ∀ z, F.val.1.val z = G.val.1.val z)
    (hV : ∀ z, F.val.2 z = G.val.2 z) : F = G :=
  Subtype.ext (Prod.ext (Subtype.ext (funext hU)) (funext hV))

/-- A group of translations preserving both domains and the differential
system acts by invertible operators on holomorphic continuations. -/
def holomorphicSolutionContinuationPeriodAction {Γ : Type*} [AddCommGroup Γ]
    (τ : Γ →+ (ι → ℂ))
    (hU : ∀ n, MapsTo (fun z => z + τ n) U U)
    (hV : ∀ n, MapsTo (fun z => z + τ n) V V)
    (hA : ∀ n i, EqOn (fun z => A i (z + τ n)) (A i) U) :
    Multiplicative Γ →* Module.End ℂ (holomorphicSolutionContinuations A U V) where
  toFun n := holomorphicSolutionContinuationTranslate (τ n.toAdd) (hU n.toAdd) (hV n.toAdd)
    (hA n.toAdd)
  map_one' := by
    apply LinearMap.ext
    intro F
    apply holomorphicSolutionContinuation_ext
    · intro z
      rw [holomorphicSolutionContinuationTranslate_left_apply]
      apply congrArg F.val.1.val
      apply Subtype.ext
      change z.val + τ 0 = z.val
      rw [map_zero, add_zero]
    · intro z
      rw [holomorphicSolutionContinuationTranslate_right_apply]
      apply congrArg F.val.2
      apply Subtype.ext
      change z.val + τ 0 = z.val
      rw [map_zero, add_zero]
  map_mul' m n := by
    apply LinearMap.ext
    intro F
    rw [Module.End.mul_apply]
    apply holomorphicSolutionContinuation_ext
    · intro z
      simp only [holomorphicSolutionContinuationTranslate_left_apply]
      apply congrArg F.val.1.val
      apply Subtype.ext
      change z.val + τ (m.toAdd + n.toAdd) = z.val + τ m.toAdd + τ n.toAdd
      rw [map_add, add_assoc]
    · intro z
      simp only [holomorphicSolutionContinuationTranslate_right_apply]
      apply congrArg F.val.2
      apply Subtype.ext
      change z.val + τ (m.toAdd + n.toAdd) = z.val + τ m.toAdd + τ n.toAdd
      rw [map_add, add_assoc]

end Langlands.Analysis
