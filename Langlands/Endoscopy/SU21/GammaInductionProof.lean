import Langlands.Endoscopy.SU21.GammaInductionStrip
import Langlands.Global.Hecke.AdelicLattice
import Langlands.LocalFactor.Abelian.ZetaAnalysisHelpers
import Langlands.LocalFactor.Abelian.GaussEpsilon
import Mathlib.Analysis.Meromorphic.Order

/-! # Induction of the Tate gamma factor through a quadratic extension -/

noncomputable section

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalClassField
open scoped Topology

namespace Langlands.Endoscopy.SU21

universe u v w

namespace NormInduction

section Gamma

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{w} q}

/-- If `χ⁻¹ = χ` and the gamma factor at `1/2` is nonzero, it equals the epsilon factor
at `1/2`. -/
theorem tateGamma_half_of_inv_eq (T : K.TopologicalData)
    (χ : @Quasicharacter K.Carrier _ T.topology)
    (ψ : @UnitaryAdditiveCharacter K.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure K.Carrier _ T.topology (@borel K.Carrier T.topology))
    (hχ : χ⁻¹ = χ) (h0 : TateRecovery.tateGamma T χ ψ μ (1 / 2) ≠ 0) :
    TateRecovery.tateGamma T χ ψ μ (1 / 2) =
      letI := T.topology
      letI := borel K.Carrier
      LocalFactor.PadicAbelian.epsilon T χ ψ μ.measure (1 / 2) := by
  let := T.topology
  let := borel K.Carrier
  have hs : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  have hdef : TateRecovery.tateGamma T χ ψ μ (1 / 2) =
      LocalFactor.PadicAbelian.epsilon T χ ψ μ.measure (1 / 2) *
        LocalFactor.PadicAbelian.lFactor T χ (1 / 2) /
          LocalFactor.PadicAbelian.lFactor T χ (1 / 2) := by
    show LocalFactor.PadicAbelian.epsilon T χ ψ μ.measure (1 / 2) *
        LocalFactor.PadicAbelian.lFactor T χ⁻¹ (1 - 1 / 2) /
          LocalFactor.PadicAbelian.lFactor T χ (1 / 2) = _
    rw [hχ, hs]
  rw [hdef] at h0 ⊢
  have hL : LocalFactor.PadicAbelian.lFactor T χ (1 / 2) ≠ 0 := by
    intro h
    rw [h, div_zero] at h0
    exact h0 rfl
  rw [mul_div_assoc, div_self hL, mul_one]

/-- For a self-dual Haar measure the epsilon factor of the trivial character at `1/2`
is `1`. -/
theorem epsilon_one_half_trivial (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace K.Carrier
    letI := borel K.Carrier
    letI : BorelSpace K.Carrier := ⟨rfl⟩
    ∀ (ψ : UnitaryAdditiveCharacter K.Carrier) (μ : AdditiveHaarMeasure K.Carrier),
      IsSelfDual ψ μ → LocalFactor.PadicAbelian.epsilon T 1 ψ μ.measure (1 / 2) = 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace K.Carrier
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  intro ψ μ hself
  have hc : T.multiplicativeConductor (1 : Quasicharacter K.Carrier) = 0 :=
    (T.multiplicativeConductor_eq_zero_iff 1).2 (fun _ _ => rfl)
  have hvol : μ.measure (LocalFactor.PadicAbelian.integerRing T) =
      ENNReal.ofReal ((T.residueCardinality : ℝ) ^ (-(T.additiveConductor ψ : ℝ) / 2)) :=
    Langlands.Global.Hecke.selfDualHaar_integerRing T ψ ⟨μ, hself⟩
  simp only [LocalFactor.PadicAbelian.epsilon, LocalFactor.PadicAbelian.epsilonAt, hc,
    ↓reduceIte]
  rw [hvol, ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    show (((1 : Quasicharacter K.Carrier) (LocalFactor.PadicAbelian.uniformizerUnit T) : ℂˣ) : ℂ)
      = 1 from rfl, one_zpow, one_mul]
  have hq : (0 : ℝ) < T.residueCardinality := by
    have := T.residueCardinality_gt_one
    exact_mod_cast (by omega : 0 < T.residueCardinality)
  rw [Real.rpow_def_of_pos hq, Complex.ofReal_exp, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast
  ring

/-- For a self-dual Haar measure the gamma factor of the trivial character at `1/2`
is `1`. -/
theorem tateGamma_one_half_trivial (T : K.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace K.Carrier
    letI := borel K.Carrier
    letI : BorelSpace K.Carrier := ⟨rfl⟩
    ∀ (ψ : UnitaryAdditiveCharacter K.Carrier) (μ : AdditiveHaarMeasure K.Carrier),
      IsSelfDual ψ μ → TateRecovery.tateGamma T 1 ψ μ (1 / 2) = 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace K.Carrier
  let := borel K.Carrier
  have : BorelSpace K.Carrier := ⟨rfl⟩
  intro ψ μ hself
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  obtain ⟨-, -, h0, -⟩ := TateRecovery.tateStrip K T 1 ψ μ (1 / 2)
    (fun _ => by simp) hself (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have hinv : (1 : Quasicharacter K.Carrier)⁻¹ = 1 := by
    ext a
    rw [show (1 : Quasicharacter K.Carrier)⁻¹ a = ((1 : Quasicharacter K.Carrier) a)⁻¹ from rfl,
      show (1 : Quasicharacter K.Carrier) a = 1 from rfl, inv_one]
  rw [tateGamma_half_of_inv_eq T 1 ψ μ hinv h0]
  exact epsilon_one_half_trivial T ψ μ hself

/-- The gamma factor is meromorphic on the whole plane. -/
theorem meromorphicOn_tateGamma (T : K.TopologicalData)
    (χ : @Quasicharacter K.Carrier _ T.topology)
    (ψ : @UnitaryAdditiveCharacter K.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure K.Carrier _ T.topology (@borel K.Carrier T.topology)) :
    MeromorphicOn (TateRecovery.tateGamma T χ ψ μ) Set.univ := by
  let := T.topology
  let := borel K.Carrier
  have hL : ∀ (κ : Quasicharacter K.Carrier) (g : ℂ → ℂ), Differentiable ℂ g → ∀ x,
      MeromorphicAt (fun s => LocalFactor.PadicAbelian.lFactor T κ (g s)) x := by
    intro κ g hg x
    unfold LocalFactor.PadicAbelian.lFactor LocalFactor.PadicAbelian.lFactorAt
    by_cases ha : T.multiplicativeConductor κ = 0
    · simp only [ha, ↓reduceIte]
      apply MeromorphicAt.inv
      apply AnalyticAt.meromorphicAt
      apply Differentiable.analyticAt
      unfold LocalFactor.PadicAbelian.spectralVariable
      fun_prop
    · simp only [ha, ↓reduceIte]
      exact MeromorphicAt.const 1 x
  have hε : Differentiable ℂ (LocalFactor.PadicAbelian.epsilon T χ ψ μ.measure) :=
    LocalFactor.PadicAbelian.epsilonAt_differentiable T _ χ _ _ _ _
  intro x _
  have h1 := (hε.analyticAt x).meromorphicAt
  have h2 := hL χ⁻¹ (fun s => 1 - s) (by fun_prop) x
  have h3 := hL χ id differentiable_id x
  exact (h1.mul h2).div h3

end Gamma

end NormInduction

open NormInduction in
/-- AGIKMS §2.7: induction of the Tate gamma factor through a quadratic extension, on the
unitary strip and on a punctured neighbourhood of every point. -/
theorem gammaInduction {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    GammaInductionStatement F E TF TE := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : BorelSpace E.Carrier := ⟨rfl⟩
  intro _ ψ dx dz η ξ hselfF hselfE hη hξ γE γF P
  obtain ⟨c, hc⟩ := strip_relation TF TE ψ dx dz η hselfF hselfE hη
  have h2 := hη.2.1
  have hηu : ∀ a, ‖(η a : ℂ)‖ = 1 := fun a => by
    have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (h2 a)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  -- a point where the sign character takes the value `-1`
  obtain ⟨a, ha⟩ : ∃ a, η a ≠ 1 := by
    by_contra h
    exact hη.1 (ContinuousMonoidHom.ext fun a => not_not.1 fun h' => h ⟨a, h'⟩)
  have ha' := normSign_eq_neg_one η h2 a ha
  have hext1 : LocalFactor.PadicAbelian.characterExtension TF η (-(-1)) = 1 := by
    rw [neg_neg, characterExtension_of_ne_zero TF η one_ne_zero,
      show Units.mk0 (1 : F.Carrier) one_ne_zero = 1 from Units.ext rfl, map_one, Units.val_one]
  have hexta : LocalFactor.PadicAbelian.characterExtension TF η (-(-(a : F.Carrier))) = -1 := by
    rw [neg_neg, characterExtension_of_ne_zero TF η a.ne_zero, Units.mk0_val, ha', Units.val_neg,
      Units.val_one]
  -- the identity on the strip, up to the constant `c * η(-1)`
  have hstrip : ∀ ξ : Quasicharacter F.Carrier, (∀ a, ‖(ξ a : ℂ)‖ = 1) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) (TF.traceCharacter TE ψ) dz s =
          c * LocalFactor.PadicAbelian.characterExtension TF η (-1) *
            TateRecovery.tateGamma TF ξ ψ dx s * TateRecovery.tateGamma TF (ξ * η) ψ dx s := by
    intro ξ hξ s hs0 hs1
    have hξη : ∀ a, ‖((ξ * η) a : ℂ)‖ = 1 := fun a => by
      rw [show (ξ * η) a = ξ a * η a from rfl, Units.val_mul, norm_mul, hξ, hηu, one_mul]
    obtain ⟨-, -, hv0, -⟩ := TateRecovery.tateStrip F TF (ξ * η) ψ dx s hξη hselfF hs0 hs1
    have h1 := hc ξ hξ s hs0 hs1 (-1) (neg_ne_zero.2 one_ne_zero)
    have h1' := hc ξ hξ s hs0 hs1 (-(a : F.Carrier)) (neg_ne_zero.2 a.ne_zero)
    rw [hext1, one_mul] at h1
    rw [hexta, neg_one_mul, ← sub_eq_add_neg] at h1'
    by_cases hp : TateRecovery.tateGamma TF (ξ * η) ψ dx s + TateRecovery.tateGamma TF ξ ψ dx s = 0
    · have hm : TateRecovery.tateGamma TF (ξ * η) ψ dx s - TateRecovery.tateGamma TF ξ ψ dx s ≠ 0 := by
        intro hm
        apply hv0
        linear_combination (hp + hm) / 2
      exact mul_right_cancel₀ hm h1'
    · exact mul_right_cancel₀ hp h1
  -- the constant, from the trivial character at `s = 1/2`
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hre0 : 0 < (1 / 2 : ℂ).re := by rw [hre]; norm_num
  have hre1 : (1 / 2 : ℂ).re < 1 := by rw [hre]; norm_num
  have hone : (1 : Quasicharacter F.Carrier).comp (localNorm TF TE) = 1 :=
    ContinuousMonoidHom.ext fun _ => rfl
  have hone' : (1 : Quasicharacter F.Carrier) * η = η := by
    ext a
    rw [show ((1 : Quasicharacter F.Carrier) * η) a = 1 * η a from rfl, one_mul]
  have hG := hstrip 1 (fun _ => by simp) (1 / 2) hre0 hre1
  obtain ⟨-, -, hη0, -⟩ := TateRecovery.tateStrip F TF η ψ dx (1 / 2) hηu hselfF hre0 hre1
  rw [hone, tateGamma_one_half_trivial TE (TF.traceCharacter TE ψ) dz hselfE,
    tateGamma_one_half_trivial TF ψ dx hselfF, hone',
    tateGamma_half_of_inv_eq TF η ψ dx (sign_inv_eq TF η h2) hη0] at hG
  have hkey : quadraticLambda TF η ψ dx *
      (c * LocalFactor.PadicAbelian.characterExtension TF η (-1)) = 1 := by
    show LocalFactor.PadicAbelian.epsilon TF η ψ dx.measure (1 / 2) * _ = 1
    linear_combination -hG
  have hstrip' : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      quadraticLambda TF η ψ dx *
          TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) (TF.traceCharacter TE ψ) dz z =
        TateRecovery.tateGamma TF ξ ψ dx z * TateRecovery.tateGamma TF (ξ * η) ψ dx z := by
    intro z hz0 hz1
    rw [hstrip ξ hξ z hz0 hz1]
    linear_combination (TateRecovery.tateGamma TF ξ ψ dx z *
      TateRecovery.tateGamma TF (ξ * η) ψ dx z) * hkey
  refine ⟨hstrip', fun t => ?_⟩
  -- meromorphic continuation off the strip
  set D : ℂ → ℂ := fun z => quadraticLambda TF η ψ dx *
      TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) (TF.traceCharacter TE ψ) dz z -
    TateRecovery.tateGamma TF ξ ψ dx z * TateRecovery.tateGamma TF (ξ * η) ψ dx z with hD
  have hDm : MeromorphicOn D Set.univ := fun x _ =>
    ((MeromorphicAt.const _ x).mul (meromorphicOn_tateGamma TE _ _ _ x trivial)).sub
      ((meromorphicOn_tateGamma TF _ _ _ x trivial).mul
        (meromorphicOn_tateGamma TF _ _ _ x trivial))
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hhalf : meromorphicOrderAt D (1 / 2) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have h : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), D z = 0 := by
      filter_upwards [hopen.mem_nhds (show (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} from
        ⟨hre0, hre1⟩)] with z hz
      exact sub_eq_zero.2 (hstrip' z hz.1 hz.2)
    exact h.filter_mono nhdsWithin_le_nhds
  have ht := hDm.meromorphicOrderAt_eq_top_of_isPreconnected (y := t) isPreconnected_univ
    trivial trivial hhalf
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 ht] with z hz
  exact sub_eq_zero.1 hz

end Langlands.Endoscopy.SU21
