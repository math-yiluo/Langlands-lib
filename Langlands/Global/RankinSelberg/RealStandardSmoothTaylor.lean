import Langlands.Global.RankinSelberg.RealStandardSmoothInclusion
import Langlands.Representation.Archimedean.RealInductionStagesAverage
import Langlands.Representation.Archimedean.WeakTaylorComposition

/-! # Taylor maps on the genuine smooth real standard carriers -/

noncomputable section

open Filter Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open DerivativeSmoothVectors InductionStages RealBlockMultiplierAnalytic RealKTypeCount
open WeakTaylorAffineIntertwiner

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

variable {r : ℕ} {ds es fs ds' es' : List RealBlock}

local notation "N" => r + 1
local notation "I" => matrixModel ℝ N
local notation:max "V" b:max => Automorphic.realStandardKFinite N b
local notation:max "R" b:max => RealStandardCompactBanach.representation (n := N) b
local notation:max "D" b:max => DerivativeSmoothVectors I (R b)

/-- A weak Taylor expansion on compact-finite vectors whose coefficients extend
continuously to the genuine smooth carriers. -/
def HasSmoothTaylor (T : ℂ → V ds →ₗ[ℂ] V es) : Prop :=
  ∃ (A : ℕ → V ds →ₗ[ℂ] V es) (C : ℕ → D ds →L[ℂ] D es),
    (∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) ∧ HasWeakTaylorCoefficients T A ∧
      ∀ d f, C d (ofCompactFinite ds f) = ofCompactFinite es (A d f)

namespace HasSmoothTaylor

theorem identity : HasSmoothTaylor (r := r) (ds := ds) (es := ds) (fun _ => LinearMap.id) := by
  refine ⟨fun d => if d = 0 then LinearMap.id else 0,
    fun d => if d = 0 then ContinuousLinearMap.id ℂ (D ds) else 0,
    fun f => IsWeaklyAnalyticAt.const f 0, ?_, ?_⟩
  · simpa only [pow_zero, one_smul] using hasWeakTaylorCoefficients_monomial (LinearMap.id : V ds →ₗ[ℂ] V ds) 0
  · intro d f
    by_cases h : d = 0
    · simp only [h, ↓reduceIte, ContinuousLinearMap.id_apply, LinearMap.id_apply]
    · simp only [ite_eq_right h, _root_.zero_apply, LinearMap.zero_apply, map_zero]

/-- Compact equivariance puts each vector family in a fixed finite degree layer. -/
theorem eventually_finiteDimensional {T : ℂ → V ds →ₗ[ℂ] V es}
    (hK : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k f, T z (kRep N ds k f) = kRep N es k (T z f))
    (f : V ds) : ∃ L : Submodule ℂ (V es), FiniteDimensional ℂ L ∧ ∀ᶠ z in 𝓝 (0 : ℂ), T z f ∈ L := by
  have hd : realStandardModule N ds ≤ principalSeries ℝ N (realPositionCharacter ds) := fun _ hf => hf.1
  have he : realStandardModule N es ≤ principalSeries ℝ N (realPositionCharacter es) := fun _ hf => hf.1
  obtain ⟨d, hd'⟩ := exists_mem_layer_degreeLE hd f
  refine ⟨layer (realStandardModule N es) (degreeLE N d), finiteDimensional_layer he _, ?_⟩
  filter_upwards [hK] with z hz
  apply mem_layer_degreeLE_of_isRealKEquivariant hd _ hd'
  intro k g
  let hg := rightTranslation_mem_kFiniteFunctions_realStandardModule N ds g.2 k.2
  let hTg := rightTranslation_mem_kFiniteFunctions_realStandardModule N es (T z g).2 k.2
  have e₁ : (⟨_, hg⟩ : V ds) = kRep N ds k g := by
    apply Subtype.ext
    funext x
    exact (kRep_apply_coe N ds k g x).symm
  have e₂ : (⟨_, hTg⟩ : V es) = kRep N es k (T z g) := by
    apply Subtype.ext
    funext x
    exact (kRep_apply_coe N es k (T z g) x).symm
  exact ⟨hg, hTg, by rw [e₁, e₂, hz]⟩

theorem comp {T : ℂ → V ds →ₗ[ℂ] V es} {U : ℂ → V es →ₗ[ℂ] V fs}
    (hT : HasSmoothTaylor (r := r) T) (hU : HasSmoothTaylor (r := r) U)
    (hK : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k f, T z (kRep N ds k f) = kRep N es k (T z f)) :
    HasSmoothTaylor (r := r) (fun z => (U z).comp (T z)) := by
  obtain ⟨A, C, hTan, hA, hC⟩ := hT
  obtain ⟨B, E, hUan, hB, hE⟩ := hU
  obtain ⟨han, hab⟩ := weakTaylorComposition T U A B hTan hA hUan hB (eventually_finiteDimensional hK)
  refine ⟨cauchyCoefficient A B, fun d => ∑ a ∈ Finset.range (d + 1), (E (d - a)).comp (C a), han, hab, ?_⟩
  intro d f
  simp only [cauchyCoefficient, LinearMap.sum_apply, LinearMap.comp_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    change E (d - a) (C a (ofCompactFinite ds f)) = ofCompactFinite fs (B (d - a) (A a f))
    rw [hC, hE]

/-- A restriction of an operator family through standard function inclusions
inherits the Taylor maps and their smooth continuous extensions. -/
theorem restrict {T : ℂ → V ds →ₗ[ℂ] V es} {U : ℂ → V ds' →ₗ[ℂ] V es'}
    (hT : HasSmoothTaylor (r := r) T) (hi : V ds' ≤ V ds) (hj : V es' ≤ V es)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f, Submodule.inclusion hj (U z f) = T z (Submodule.inclusion hi f)) :
    HasSmoothTaylor (r := r) U := by
  obtain ⟨A, C, hAn, hA, hC⟩ := hT
  let i := Submodule.inclusion hi
  let j := Submodule.inclusion hj
  obtain ⟨L, hL⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hj))
  have hLi (f : V es') : L (j f) = f := LinearMap.congr_fun hL f
  have hU₀ (f : V ds') : (fun z => U z f) =ᶠ[𝓝 (0 : ℂ)] fun z => L (T z (i f)) := by
    filter_upwards [h] with z hz
    rw [← hz f]
    exact (hLi _).symm
  let B (d : ℕ) := L.comp ((A d).comp i)
  have hB (d : ℕ) (f : V ds') : j (B d f) = A d (i f) := by
    have hm : A d (i f) ∈ j.range := hA.mem_of_eventually_mem d (i f) _ (by
      filter_upwards [h] with z hz
      exact ⟨U z f, hz f⟩)
    obtain ⟨v, hv⟩ := hm
    change j (L (A d (i f))) = A d (i f)
    rw [← hv, hLi]
  obtain ⟨I₀, _, _, hI⟩ := realStandardSmoothInclusion (r := r) ds' ds hi
  obtain ⟨J, hJ, _, hJ₀⟩ := realStandardSmoothInclusion (r := r) es' es hj
  have hE (d : ℕ) : ∃ E : D ds' →L[ℂ] D es',
      ∀ f, E (ofCompactFinite ds' f) = ofCompactFinite es' (B d f) := by
    obtain ⟨E, _, hE⟩ := exists_smoothFactor_of_compactFinite ((C d).comp I₀) J hJ (B d) fun f => by
      change C d (I₀ (ofCompactFinite ds' f)) = _
      rw [hI, hC, hJ₀, show Submodule.inclusion hj (B d f) = A d (i f) from hB d f]
    exact ⟨E, hE⟩
  choose E hE using hE
  refine ⟨B, E, ?_, ?_, hE⟩
  · intro f ℓ
    have he : (fun z => ℓ (U z f)) =ᶠ[𝓝 (0 : ℂ)] fun z => (ℓ.comp L) (T z (i f)) :=
      (hU₀ f).mono fun _ hz => congrArg ℓ hz
    exact (hAn (i f) (ℓ.comp L)).congr he.symm
  · intro d f ℓ
    have he : (fun z => ℓ (U z f)) =ᶠ[𝓝 (0 : ℂ)] fun z => (ℓ.comp L) (T z (i f)) :=
      (hU₀ f).mono fun _ hz => congrArg ℓ hz
    rw [he.iteratedDeriv_eq d]
    exact hA d (i f) (ℓ.comp L)

end HasSmoothTaylor

/-- Composition and restriction preserve Taylor expansions with continuous
coefficients on the genuine smooth standard modules. -/
def RealStandardSmoothTaylorStatement (r : ℕ) : Prop :=
  ∀ (ds es fs : List RealBlock) (T : ℂ → Automorphic.realStandardKFinite (r + 1) ds →ₗ[ℂ]
    Automorphic.realStandardKFinite (r + 1) es)
    (U : ℂ → Automorphic.realStandardKFinite (r + 1) es →ₗ[ℂ] Automorphic.realStandardKFinite (r + 1) fs),
    HasSmoothTaylor T → HasSmoothTaylor U →
    (∀ᶠ z in 𝓝 (0 : ℂ), ∀ k f, T z (kRep (r + 1) ds k f) = kRep (r + 1) es k (T z f)) →
    HasSmoothTaylor (fun z => (U z).comp (T z))

theorem realStandardSmoothTaylor : RealStandardSmoothTaylorStatement r :=
  fun _ _ _ _ _ hT hU hK => hT.comp hU hK

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
