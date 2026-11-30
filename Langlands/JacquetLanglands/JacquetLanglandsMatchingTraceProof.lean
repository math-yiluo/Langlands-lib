import Langlands.JacquetLanglands.JacquetLanglandsMatchingTraceStatement
import Langlands.JacquetLanglands.DivisionMatchingIntegralProof
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.HarmonicAnalysis.Distribution.OpenRestrictionLocalityProof

/-! # Local character values and Haar integration for matching tests -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Filter HarmonicAnalysis TraceFormula QuotientIntegration
open BaseChange (IsEllipticSupported)
open CentralSimple (reducedDegree finrank_eq_reducedDegree_mul_self)
open scoped _root_.Topology Classical

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

universe u uV uW

section LocalValues

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (Θ : Distribution X)

private def localValue (x : X) : ℂ :=
  if h : ∃ c, HasLocalValue μ Θ x c then h.choose else 0

private theorem localValue_eq {x : X} {c : ℂ} (h : HasLocalValue μ Θ x c) :
    localValue μ Θ x = c := by
  classical
  rw [localValue, dite_eq_left ⟨c, h⟩]
  exact (Exists.choose_spec (⟨c, h⟩ : ∃ c, HasLocalValue μ Θ x c)).unique h

private theorem localValue_eqOn {U : Set X} (hU : IsOpen U) {c : ℂ}
    (h : ∀ f : SchwartzBruhat X, Function.support f ⊆ U → Θ f = c * ∫ y, f y ∂μ) :
    Set.EqOn (localValue μ Θ) (fun _ => c) U :=
  fun _ hx => localValue_eq μ Θ ⟨U, hU, hx, h⟩

private def supportedLocalValue (f : SchwartzBruhat X)
    (hf : ∀ x, f x ≠ 0 → ∃ c, HasLocalValue μ Θ x c) : LocallyConstant X ℂ where
  toFun x := if f x = 0 then 0 else localValue μ Θ x
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    classical
    by_cases hx : f x = 0
    · filter_upwards [f.locallyConstant.eventually_eq x] with y hy
      simp [hy, hx]
    · obtain ⟨c, U, hU, hxU, hval⟩ := hf x hx
      have heq := localValue_eqOn μ Θ hU hval
      filter_upwards [f.locallyConstant.eventually_eq x, hU.mem_nhds hxU] with y hy hyU
      simp [hy, hx, heq hxU, heq hyU]

private theorem supportedLocalValue_mul (f : SchwartzBruhat X)
    (hf : ∀ x, f x ≠ 0 → ∃ c, HasLocalValue μ Θ x c) (x : X) :
    supportedLocalValue μ Θ f hf x * f x = localValue μ Θ x * f x := by
  classical
  by_cases h : f x = 0 <;> simp [supportedLocalValue, h]

private theorem apply_eq_integral_localValue (f : SchwartzBruhat X)
    (hf : ∀ x, f x ≠ 0 → ∃ c, HasLocalValue μ Θ x c) :
    Θ f = ∫ x, localValue μ Θ x * f x ∂μ := by
  classical
  let w := supportedLocalValue μ Θ f hf
  let Δ := Θ - Distribution.density μ w
  have hΔ : Δ ∈ Distribution.supportedOn (Function.support (f : X → ℂ))ᶜ := by
    apply Distribution.openRestrictionLocality
    intro x hx
    have hx' : f x ≠ 0 := by simpa using hx
    obtain ⟨c, U, hU, hxU, hval⟩ := hf x hx'
    let N := U ∩ Function.support (f : X → ℂ)
    have hN : IsOpen N := hU.inter (Hecke.TestFunction.isClopen_support f).isOpen
    refine ⟨N, hN, ⟨hxU, hx'⟩, ?_⟩
    apply LinearMap.ext
    intro g
    let k := SchwartzBruhat.extendZero hN g
    have hk : Function.support (k : X → ℂ) ⊆ N :=
      subset_closure.trans (SchwartzBruhat.tsupport_extendZero_subset hN g)
    change Θ k - Distribution.density μ w k = 0
    rw [hval k (hk.trans Set.inter_subset_left), Distribution.density_apply,
      ← integral_const_mul, sub_eq_zero]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : k y = 0
    · simp [hy]
    · obtain ⟨hyU, hyf⟩ := hk hy
      have hwy : w y = c := by
        change (if f y = 0 then 0 else localValue μ Θ y) = c
        rw [ite_eq_right hyf, localValue_eqOn μ Θ hU hval hyU]
      change c * k y = w y * k y
      rw [hwy]
  have hzero := hΔ f (fun y hy => not_not.mp hy)
  change Θ f - Distribution.density μ w f = 0 at hzero
  rw [sub_eq_zero, Distribution.density_apply] at hzero
  exact hzero.trans (integral_congr_ae
    (Eventually.of_forall (supportedLocalValue_mul μ Θ f hf)))

end LocalValues

private theorem orbitalIntegral_mul_of_constant_on_orbit {G : Type*} [Group G]
    (g : G) [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) g))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) g))) (w f : G → ℂ)
    (c : ℂ) (hw : ∀ x, w (x⁻¹ * g * x) = c) :
    orbitalIntegral g ν (fun x => w x * f x) = c * orbitalIntegral g ν f := by
  have heq : twistedOrbitFunction (MonoidHom.id G) g (fun x => w x * f x) =
      fun q => c * twistedOrbitFunction (MonoidHom.id G) g f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, hw x]
  simp only [orbitalIntegral, twistedOrbitalIntegral, heq, integral_const_mul]

/-- The local character identity gives the signed trace identity on matching
regular-supported test functions. -/
theorem jacquetLanglandsMatchingTrace :
    JacquetLanglandsMatchingTraceStatement.{u, uV, uW} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hdim
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let _ : MeasurableSpace Dˣ := borel _
  have _ : BorelSpace Dˣ := ⟨rfl⟩
  have := Langlands.JacquetLanglands.isTopologicalRing F D
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  intro V _ _ W _ _ ρ ρ' h μ _ μ' _ f f' hf hf' hm
  let Θ := Character.distribution μ ρ h.isAdmissible
  let Θ' := Character.distribution μ' ρ' h.isAdmissible_right
  let s : ℂ := (-1) ^ (n - 1)
  have hd : reducedDegree F D = n := by
    apply (pow_left_inj₀ (by omega) (by omega) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [pow_two (reducedDegree F D), ← finrank_eq_reducedDegree_mul_self F D, hdim]
  have hvals (g : GeneralLinear n F) (g' : Dˣ) (hc : Corresponds F D g g') :
      ∃ c, HasCharacterValue ρ h.isAdmissible g (s * c) ∧
        HasCharacterValue ρ' h.isAdmissible_right g' c := h.2.2.2.2.2.2 g g' hc
  have hval (g : GeneralLinear n F) (hg : f g ≠ 0) :
      ∃ c, HasLocalValue μ Θ g c := by
    obtain ⟨g', hc⟩ := regularEllipticCorrespondence F D n hdim g (hf g hg)
    obtain ⟨c, hc, _⟩ := hvals g g' hc
    exact ⟨s * c, hc μ⟩
  have hval' (g' : Dˣ) (hg' : f' g' ≠ 0) :
      ∃ c, HasLocalValue μ' Θ' g' c := by
    have h := exists_corresponds F D g' (hf' g' hg')
    rw [hd] at h
    obtain ⟨g, hc⟩ := h
    obtain ⟨c, _, hc⟩ := hvals g g' hc
    exact ⟨c, hc μ'⟩
  let k := Distribution.multiplyTest (supportedLocalValue μ Θ f hval) f
  let k' := s • Distribution.multiplyTest (supportedLocalValue μ' Θ' f' hval') f'
  have hk (g : GeneralLinear n F) : k g = localValue μ Θ g * f g :=
    supportedLocalValue_mul μ Θ f hval g
  have hk' (g' : Dˣ) : k' g' = (s * localValue μ' Θ' g') * f' g' := by
    change s * (supportedLocalValue μ' Θ' f' hval' g' * f' g') = _
    rw [supportedLocalValue_mul, mul_assoc]
  have he : IsEllipticSupported (k : GeneralLinear n F → ℂ) :=
    fun g hg => hf g (right_ne_zero_of_mul (hk g ▸ hg))
  have he' : IsDivisionRegularSupported F D (k' : Dˣ → ℂ) :=
    fun g' hg' => hf' g' (right_ne_zero_of_mul (hk' g' ▸ hg'))
  have hmatching : AreMatching μ μ' (k : GeneralLinear n F → ℂ) (k' : Dˣ → ℂ) := by
    apply (areMatching_iff_of_isEllipticSupported he).2
    intro g g' hc μg _ _ μg' _ _ ν ν' hν hν' hassoc
    obtain ⟨c, hg, hg'⟩ := hvals g g' hc
    have hl (x : GeneralLinear n F) : localValue μ Θ (x⁻¹ * g * x) = s * c :=
      localValue_eq μ Θ (hg.conjugate x μ)
    have hr (x : Dˣ) : s * localValue μ' Θ' (x⁻¹ * g' * x) = s * c :=
      congrArg (s * ·) (localValue_eq μ' Θ' (hg'.conjugate x μ'))
    rw [funext hk, funext hk', orbitalIntegral_mul_of_constant_on_orbit g ν _ _ _ hl,
      orbitalIntegral_mul_of_constant_on_orbit g' ν' _ _ _ hr]
    rw [hm.2 g g' hc μg μg' ν ν' hν hν' hassoc]
  change Θ f = s * Θ' f'
  rw [apply_eq_integral_localValue μ Θ f hval, apply_eq_integral_localValue μ' Θ' f' hval',
    ← integral_const_mul]
  simp_rw [← mul_assoc s, ← hk', ← hk]
  exact divisionMatchingIntegral F D n hdim μ μ' k k' he he'
    (Distribution.test_integrable μ k) (Distribution.test_integrable μ' k') hmatching

end Langlands.JacquetLanglands
