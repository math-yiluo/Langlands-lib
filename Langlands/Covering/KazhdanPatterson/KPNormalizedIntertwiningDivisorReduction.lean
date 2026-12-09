import Mathlib.Analysis.Complex.CauchyIntegral
import Langlands.Covering.BorelBruhatCosets
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCocycleStatement
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-!
# The normalized intertwining operators on root divisors, from the simple roots and the cocycle

This module proves that `KPNormalizedIntertwiningSimpleDivisorStatement` and
`KPNormalizedIntertwiningCocycleStatement` imply `KPNormalizedIntertwiningDivisorStatement`: for
a family `N` of normalized intertwining operators of Kazhdan and Patterson, `N (w s_α) (F ν) =
N w (F ν)` on the divisor `χ_α ‖·‖^{n(νᵢ - νⱼ)} = 1` of every positive root `α = (i, j)` in the
strip `n⟨λ + Re ν, β⟩ > -1`.

On the divisor the real parts satisfy `λᵢ + Re νᵢ = λⱼ + Re νⱼ`. Near the centre `λ + Re ν = 0`
of the line through `ν` inside the divisor, `s_α = u⁻¹ s_{(i, i+1)} u` with `u` the transposition
of `j` and `i + 1`, and the cocycle relation reduces the identity to the simple root `(i, i + 1)`
of the conjugate character `ᵘω`. The identity theorem on that line extends it to `ν`. See the
paired Markdown.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open NormalizedIntertwiningOperator
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

/-- Conjugating a diagonal matrix by a permutation matrix permutes its entries. -/
private theorem permutation_conj_diagonal {R : Type*} [CommRing R] {r : ℕ}
    (w : Equiv.Perm (Fin r)) (t : Fin r → Rˣ) :
    permutation r R w * GroupScheme.GeneralLinear.diagonalMatrixUnits R t *
        (permutation r R w)⁻¹ =
      GroupScheme.GeneralLinear.diagonalMatrixUnits R (fun i => t (w⁻¹ i)) := by
  apply Units.ext
  ext i j
  rw [permutation_conjugate_entry]
  simp only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply,
    (w⁻¹).injective.eq_iff]

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}

/-- The root character of `(i, j)` for `ω` is the root character of `(u i, u j)` for the
conjugate `ᵘω = kpEisensteinWeylCharacter u ω` of `ω` by the lift of the permutation matrix of
`u`. -/
theorem IsKPRootPowerHeckeCharacter.weyl {σ : RationalGL K r →* D.cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {i j : Fin r} {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) (u : Equiv.Perm (Fin r)) :
    IsKPRootPowerHeckeCharacter D c (kpEisensteinWeylCharacter D c σ hσ u ω) (u i) (u j) χ := by
  intro x m m' hm hm' hY
  set g := σ (GroupScheme.GeneralLinear.permGL K u) with hg
  have hconj : IsConjugateCharacter g ω (kpEisensteinWeylCharacter D c σ hσ u ω) :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ u ω _).mpr rfl
  have hpg : kpNumberFieldAdelicProjection D g = permutation r (Adeles K) u := by
    rw [hg, hσ]
    change Matrix.GeneralLinearGroup.map _ _ = _
    rw [GroupScheme.GeneralLinear.map_permGL, permGL_eq_permutation]
  have hp : ∀ (y : D.cocycle.Extension) (t : Fin r → (AdeleRing (𝓞 K) K)ˣ),
      kpNumberFieldAdelicProjection D y =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) t →
      kpNumberFieldAdelicProjection D (g⁻¹ * y * g) =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) (fun k => t (u k)) := by
    intro y t hy
    rw [map_mul, map_mul, map_inv, hpg, hy]
    simpa only [map_inv, inv_inv] using permutation_conj_diagonal u⁻¹ t
  have hm₀ := hp m _ hm
  have hm₀' := hp m' _ hm'
  have e₁ : (fun k => (Pi.mulSingle (u i) x * Pi.mulSingle (u j) x⁻¹ :
      Fin r → (AdeleRing (𝓞 K) K)ˣ) (u k)) = Pi.mulSingle i x * Pi.mulSingle j x⁻¹ := by
    funext k
    simp only [Pi.mul_apply, Pi.mulSingle_apply, u.injective.eq_iff]
  have e₂ : (fun k => (Pi.mulSingle (u i) (-1) : Fin r → (AdeleRing (𝓞 K) K)ˣ) (u k)) =
      Pi.mulSingle i (-1) := by
    funext k
    simp only [Pi.mulSingle_apply, u.injective.eq_iff]
  rw [e₁] at hm₀
  rw [e₂] at hm₀'
  have hY₀ := rootPower_mem_kpPowerCenterPreimage D c i j x _ _ hm₀ hm₀'
  rw [hχ x _ _ hm₀ hm₀' hY₀]
  symm
  apply hconj.apply_eq
  have hc : ∀ y : D.cocycle.Extension, g⁻¹ * y * g = MulAut.conj g⁻¹ y := fun y => by
    rw [MulAut.conj_apply, inv_inv]
  simp only [hc, map_mul, map_pow, map_inv]

/-- On the divisor `χ ‖·‖^{n(νᵢ - νⱼ)} = 1` of the root character `χ` of `(i, j)`, `i ≠ j`, at a
quasicharacter with real exponent `λ`, the real parts satisfy `λᵢ + Re νᵢ = λⱼ + Re νⱼ`. -/
theorem IsKPRootPowerHeckeCharacter.add_re_eq_of_divisor {ω : kpPowerCenterPreimage D c →* ℂˣ}
    {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c ω l) {i j : Fin r} (hij : i ≠ j)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) {ν : Fin r → ℂ}
    (hdiv : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν i - ν j)) = 1) :
    l i + (ν i).re = l j + (ν j).re := by
  obtain ⟨x, hx⟩ := exists_full_ne_one K
  have hpos := IdeleAbsoluteValue.full_pos K x
  have h := congrArg norm (hdiv x)
  rw [norm_mul, hχ.norm_onIdeles hl hij x, Complex.norm_cpow_eq_rpow_re_of_pos hpos, norm_one,
    ← Real.rpow_add hpos] at h
  have hlog := congrArg Real.log h
  rw [Real.log_rpow hpos, Real.log_one] at hlog
  have hy := (mul_eq_zero.mp hlog).resolve_right (Real.log_ne_zero_of_pos_of_ne_one hpos hx)
  have hre : ((n : ℂ) * (ν i - ν j)).re = n * ((ν i).re - (ν j).re) := by
    simp [Complex.mul_re]
  rw [hre] at hy
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h' : (n : ℝ) * ((l i + (ν i).re) - (l j + (ν j).re)) = 0 := by
    linear_combination hy
  linarith [(mul_eq_zero.mp h').resolve_left hn]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ}

/-- The identity `N (w s_α) (F ν) = N w (F ν)` on the divisor of a positive root `α = (i, j)` at
the points `ν` with `|n((λ_m + Re ν_m) - (λ_k + Re ν_k))| < 1` for all `k`, `m`, from the
simple-root identity and the cocycle relation: with `u` the transposition of `j` and `i + 1` and
`s₀` that of `i` and `i + 1`, `w s_α = (w u⁻¹ s₀) u`. -/
theorem KPNormalizedIntertwiningCocycleProperties.swap_eq_of_near_center
    (hS : KPNormalizedIntertwiningSimpleDivisorProperties D c hOpen hπ hA σ hσ ε)
    (hC : KPNormalizedIntertwiningCocycleProperties D c hOpen hπ hA σ hσ ε)
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {i j : Fin r} (hij : i < j) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) (w : Equiv.Perm (Fin r))
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) {ν : Fin r → ℂ}
    (hν : ∀ k m : Fin r, (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1)
    (hdiv : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν i - ν j)) = 1) :
    N (w * Equiv.swap i j) (F ν) = N w (F ν) := by
  have hj := j.isLt
  have hij' : i.val < j.val := hij
  let k₁ : Fin r := ⟨i.val + 1, by omega⟩
  have hk₁i : i ≠ k₁ := fun h => by
    have := congrArg Fin.val h
    simp [k₁] at this
  let u := Equiv.swap j k₁
  let s₀ := Equiv.swap i k₁
  have hui : u i = i := Equiv.swap_apply_of_ne_of_ne hij.ne hk₁i
  have huj : u j = k₁ := Equiv.swap_apply_left j k₁
  have huinv : u⁻¹ = u := Equiv.swap_inv j k₁
  have huk₁ : u⁻¹ k₁ = j := by rw [huinv]; exact Equiv.swap_apply_right j k₁
  have huinvi : u⁻¹ i = i := by rw [huinv]; exact hui
  have hs₀ : s₀ = u * Equiv.swap i j * u⁻¹ := by
    rw [← Equiv.swap_apply_apply, hui, huj]
  have hperm : w * Equiv.swap i j = w * u⁻¹ * s₀ * u := by
    rw [hs₀]
    group
  -- the conjugate data
  let ω₁ := kpEisensteinWeylCharacter D c σ hσ u ω
  have hconj₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K u)) ω ω₁ :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ u ω ω₁).mpr rfl
  have hω₁ : IsKPEisensteinCharacter D c σ ε ω₁ := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω u
  have hl₁ : IsKPEisensteinExponent D c ω₁ (fun k => l (u⁻¹ k)) :=
    IsKPEisensteinExponent.weyl D c σ hσ hl u
  have hχ₁ : IsKPRootPowerHeckeCharacter D c ω₁ i k₁ χ := by
    have := hχ.weyl hσ u
    rwa [hui, huj] at this
  have hconj₂ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K s₀)) ω₁
      (kpEisensteinWeylCharacter D c σ hσ s₀ ω₁) :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s₀ ω₁ _).mpr rfl
  -- the cocycle relation for `(w u⁻¹ s₀) u` and for `(w u⁻¹) u`
  obtain ⟨⟨f₁, hf₁, hF₁⟩, h₁⟩ := hC μ hμ N hN ω l hω hl (w * u⁻¹ * s₀) u ω₁ hconj₁ f hf F hF ν
    (fun k m _ => hν k m) (fun k m _ => hν _ _)
  obtain ⟨-, h₄⟩ := hC μ hμ N hN ω l hω hl (w * u⁻¹) u ω₁ hconj₁ f hf F hF ν
    (fun k m _ => hν k m) (fun k m _ => hν _ _)
  -- the cocycle relation for `(w u⁻¹) s₀` at the conjugate data
  obtain ⟨-, h₂⟩ := hC μ hμ N hN ω₁ (fun k => l (u⁻¹ k)) hω₁ hl₁ (w * u⁻¹) s₀ _ hconj₂ f₁ hf₁
    (flatBorelFamily (kpNumberFieldAdelicProjection D) f₁)
    (isFlatBorelFamily_flatBorelFamily _ _) (fun k => ν (u⁻¹ k))
    (fun k m _ => hν _ _) (fun k m _ => hν _ _)
  -- the simple root `(i, i + 1)` at the conjugate data
  have hdiv₁ : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^
        ((n : ℂ) * (ν (u⁻¹ i) - ν (u⁻¹ k₁))) = 1 := by
    rw [huinvi, huk₁]
    exact hdiv
  have h₃ := hS μ hμ N hN ω₁ (fun k => l (u⁻¹ k)) hω₁ hl₁ i k₁ rfl χ hχ₁ f₁ hf₁
    (flatBorelFamily (kpNumberFieldAdelicProjection D) f₁)
    (isFlatBorelFamily_flatBorelFamily _ _) (fun k => ν (u⁻¹ k)) (fun k m _ => hν _ _) hdiv₁
  rw [hperm, h₁, ← hF₁, h₂, h₃, hF₁, ← h₄, inv_mul_cancel_right]

/-- **Reduction.** On a cover all of whose Kazhdan–Patterson characters have root characters
that are Hecke characters, `KPNormalizedIntertwiningSimpleDivisorProperties` and
`KPNormalizedIntertwiningCocycleProperties` imply `KPNormalizedIntertwiningDivisorProperties`. -/
theorem kpNormalizedIntertwiningDivisorProperties_of_inputs
    (hroot : ∀ ω : kpPowerCenterPreimage D c →* ℂˣ, IsKPEisensteinCharacter D c σ ε ω →
      ∀ i j : Fin r, i ≠ j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ)
    (hS : KPNormalizedIntertwiningSimpleDivisorProperties D c hOpen hπ hA σ hσ ε)
    (hC : KPNormalizedIntertwiningCocycleProperties D c hOpen hπ hA σ hσ ε) :
    KPNormalizedIntertwiningDivisorProperties D c hOpen hπ hA σ hσ ε := by
  classical
  intro μ hμ N hN ω l hω hl i j hij χ hχ w f hf F hF ν hν hdiv
  -- root characters and completed L-functions of all positive roots
  have hex : ∀ k m : Fin r, ∃ χ' : HeckeCharacter K,
      k < m → IsKPRootPowerHeckeCharacter D c ω k m χ' := by
    intro k m
    by_cases hkm : k < m
    · obtain ⟨χ', h'⟩ := hroot ω hω k m hkm.ne
      exact ⟨χ', fun _ => h'⟩
    · exact ⟨1, fun h' => absurd h' hkm⟩
  choose χs hχs using hex
  choose Λ hΛ using fun k m => HeckeCharacter.exists_isCompletedLFunction (χs k m)
  choose Λ' hΛ' using fun k m => HeckeCharacter.exists_isCompletedLFunction (χs k m)⁻¹
  have hhol : ∀ (w' : Equiv.Perm (Fin r)) (g : D.cocycle.Extension),
      DifferentiableOn ℂ (fun ν => N w' (F ν) g) {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
        (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := fun w' g =>
    (hN ω l hω hl χs hχs Λ Λ' (fun k m _ => hΛ k m) (fun k m _ => hΛ' k m) w' f hf F hF g).1
  have h0 := hχ.add_re_eq_of_divisor hl hij.ne hdiv
  -- the complex line through `ν` inside the divisor, centred where `λ + Re ν = 0`
  let e : Fin r → ℝ := fun k => l k + (ν k).re
  let L : ℂ → Fin r → ℂ := fun z k => ν k - (e k : ℂ) + z * (e k : ℂ)
  have hLre : ∀ z k, l k + (L z k).re = z.re * e k := by
    intro z k
    simp only [L, e, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hLdiff : ∀ z, L z i - L z j = ν i - ν j := by
    intro z
    have hij' : (e i : ℂ) = e j := by
      simp only [e]
      exact_mod_cast h0
    simp only [L, hij']
    ring
  have hL1 : L 1 = ν := by
    funext k
    simp only [L]
    ring
  have hLd : Differentiable ℂ L := by
    rw [differentiable_pi]
    intro k
    exact (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  let T : Set ℂ := {z | ∀ k m : Fin r, k < m → (n : ℝ) * (z.re * e m - z.re * e k) < 1}
  have hTS : Set.MapsTo L T {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := by
    intro z hz k m hkm
    rw [hLre, hLre]
    exact hz k m hkm
  have hTeq : T = L ⁻¹' {ν : Fin r → ℂ | ∀ k m : Fin r, k < m →
      (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1} := by
    ext z
    simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, hLre]
  have hTopen : IsOpen T := by
    rw [hTeq]
    exact (isOpen_strip n l).preimage hLd.continuous
  have hTconv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab k m hkm
    have key : ∀ X Y : ℝ, X < 1 → Y < 1 → a * X + b * Y < 1 := by
      intro X Y hX hY
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hX ha', mul_le_mul_of_nonneg_left hY.le hb]
      · have hb1 : b = 1 := by linarith
        rw [← ha', hb1]
        simpa using hY
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by
      simp [Complex.add_re]
    have := key _ _ (hx k m hkm) (hy k m hkm)
    rw [hre]
    linarith
  have h0T : (0 : ℂ) ∈ T := by
    intro k m _
    simp
  have h1T : (1 : ℂ) ∈ T := by
    intro k m hkm
    simpa [e] using hν k m hkm
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k m : Fin r, (n : ℝ) * (z.re * e m - z.re * e k) < 1 := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro m
    have hc : Continuous (fun z : ℂ => (n : ℝ) * (z.re * e m - z.re * e k)) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  funext g
  let φ : ℂ → ℂ := fun z => N (w * Equiv.swap i j) (F (L z)) g - N w (F (L z)) g
  have hφ : DifferentiableOn ℂ φ T :=
    ((hhol _ g).comp hLd.differentiableOn hTS).sub ((hhol w g).comp hLd.differentiableOn hTS)
  have hφ0 : φ =ᶠ[𝓝 0] 0 := by
    filter_upwards [hnear] with z hz
    simp only [φ, Pi.zero_apply, sub_eq_zero]
    refine congrFun (KPNormalizedIntertwiningCocycleProperties.swap_eq_of_near_center hS hC hμ hN
      hω hl hij hχ w hf hF (fun k m => ?_) (fun x => ?_)) g
    · rw [hLre, hLre]
      exact hz k m
    · rw [hLdiff z]
      exact hdiv x
  have h1 := (hφ.analyticOnNhd hTopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hTconv.isPreconnected h0T hφ0 h1T
  simp only [φ, hL1, Pi.zero_apply, sub_eq_zero] at h1
  exact h1

end Properties

/-- **Reduction.** `KPNormalizedIntertwiningSimpleDivisorStatement` and
`KPNormalizedIntertwiningCocycleStatement` imply `KPNormalizedIntertwiningDivisorStatement`. -/
theorem kpNormalizedIntertwiningDivisorStatement_of_inputs
    (hS : KPNormalizedIntertwiningSimpleDivisorStatement.{u})
    (hC : KPNormalizedIntertwiningCocycleStatement.{u}) :
    KPNormalizedIntertwiningDivisorStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpNormalizedIntertwiningDivisorProperties_of_inputs
    (fun ω hω i j hij => kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen
      hπ _ (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff
        hTor) ε ω hω hij)
    (hS K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hC K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson
