import Langlands.Covering.KazhdanPatterson.KPRealCompactProfiles
import Langlands.Covering.KazhdanPatterson.KPRealCotangentEntire
import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningConvergence
import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningJetStep
import Langlands.Global.RankinSelberg.UnfoldingWeylCompact

/-! # Entire regularization of real covered intertwining integrals -/

noncomputable section

open NumberField Langlands.KTheory Set MeasureTheory TopologicalSpace
open Langlands.Archimedean Langlands.Archimedean.RealBlockFourierFinite
open Langlands.Archimedean.RealBlockRotation
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GeneralLinear.PositiveSpherical Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.RankinSelbergGlobal (permutation_mem_unitary)
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Classical ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K)

local notation "V" => (Fin (m + 1) → ℂ)
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ(" a "," b ")" => realCompletionCharacterData hv ((χ a b).infiniteComponent v)

/-- The factors are indexed by the roots of the integration subgroup, pulled
back to the positive input roots. -/
def kpRealCoveredWeylDenominator (s : Equiv.Perm (Fin (m + 1))) (ν : V) : ℂ :=
  ∏ a : InversionRoot s,
    let i := s⁻¹ a.val.2
    let j := s⁻¹ a.val.1
    dᵥ(i, j).lFactor.denominator ((n : ℂ) * (ν i - ν j))

private theorem inverse_simple_mul_apply {i j : Fin (m + 1)}
    (t : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    (simpleReflection i j * t)⁻¹ (simpleReflection i j x) = t⁻¹ x := by
  rw [mul_inv_rev, Equiv.Perm.mul_apply]
  exact congrArg (fun y => t⁻¹ y) ((simpleReflection i j).symm_apply_apply x)

private theorem simple_pullback_lt {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    {t : Equiv.Perm (Fin (m + 1))}
    (hlen : permutationInversionCount (m + 1) (simpleReflection i j * t) =
      permutationInversionCount (m + 1) (simpleReflection i j) + permutationInversionCount (m + 1) t) :
    t.symm i < t.symm j := by
  let τ := simpleReflection i j
  let a : InversionRoot τ := ⟨(i, j), (isInversionRoot_simpleReflection_iff hij.symm).mpr ⟨rfl, rfl⟩⟩
  let b := (inversionRootSumEquiv hlen).symm (Sum.inr a)
  have hb : (τ * t)⁻¹ b.val.2 < (τ * t)⁻¹ b.val.1 := b.property.2
  change (τ * t)⁻¹ j < (τ * t)⁻¹ i at hb
  have h₁ : (τ * t)⁻¹ j = t.symm i := by
    simpa only [τ, simpleReflection, Equiv.swap_apply_left, Equiv.Perm.inv_def] using
      inverse_simple_mul_apply (i := i) (j := j) t i
  have h₂ : (τ * t)⁻¹ i = t.symm j := by
    simpa only [τ, simpleReflection, Equiv.swap_apply_right, Equiv.Perm.inv_def] using
      inverse_simple_mul_apply (i := i) (j := j) t j
  rwa [h₁, h₂] at hb

omit [NeZero n] in
private theorem kpRealCoveredWeylDenominator_mul_simple {i j : Fin (m + 1)}
    (hij : j.val = i.val + 1) {t : Equiv.Perm (Fin (m + 1))}
    (hlen : permutationInversionCount (m + 1) (simpleReflection i j * t) =
      permutationInversionCount (m + 1) (simpleReflection i j) + permutationInversionCount (m + 1) t)
    (ν : V) :
    kpRealCoveredWeylDenominator (n := n) hv χ (simpleReflection i j * t) ν =
      kpRealCoveredWeylDenominator (n := n) hv χ t ν *
        dᵥ(t.symm i, t.symm j).lFactor.denominator ((n : ℂ) * (ν (t.symm i) - ν (t.symm j))) := by
  let τ := simpleReflection i j
  let h (a : InversionRoot (τ * t)) :=
    dᵥ((τ * t)⁻¹ a.val.2, (τ * t)⁻¹ a.val.1).lFactor.denominator
      ((n : ℂ) * (ν ((τ * t)⁻¹ a.val.2) - ν ((τ * t)⁻¹ a.val.1)))
  change (∏ a, h a) = _
  rw [← (inversionRootSumEquiv hlen).symm.prod_comp h, Fintype.prod_sum_type]
  congr 1
  · unfold kpRealCoveredWeylDenominator
    apply Finset.prod_congr rfl
    intro a _
    simp only [h, inversionRootSumEquiv_symm_inl, τ, inverse_simple_mul_apply]
  · let := simpleRootUnique hij.symm
    rw [Fintype.prod_unique]
    have h₁ : (τ * t)⁻¹ j = t.symm i := by
      simpa only [τ, simpleReflection, Equiv.swap_apply_left, Equiv.Perm.inv_def] using
        inverse_simple_mul_apply (i := i) (j := j) t i
    have h₂ : (τ * t)⁻¹ i = t.symm j := by
      simpa only [τ, simpleReflection, Equiv.swap_apply_right, Equiv.Perm.inv_def] using
        inverse_simple_mul_apply (i := i) (j := j) t j
    change dᵥ((τ * t)⁻¹ j, (τ * t)⁻¹ i).lFactor.denominator
      ((n : ℂ) * (ν ((τ * t)⁻¹ j) - ν ((τ * t)⁻¹ i))) = _
    rw [h₁, h₂]

private def realAngularAmplitude {G : Type*} [Group G] (n : ℕ) (p : Fin 2)
    (k : ℝ → G) (d : G) (F : G → ℂ) : ℝ → ℂ :=
  if n = 1 then fun θ => (F (k θ * d) + (-1 : ℂ) ^ p.val * F (k θ * (k Real.pi * d))) / 2
  else fun θ => F (k θ * d)

private theorem halfTurnSign_sq (p : Fin 2) :
    (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ p.val = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem exists_entire_angularAmplitude {G : Type*} [Group G] (n : ℕ) (p : Fin 2)
    (k : ℝ → G) (d : G) (F : G → ℂ) (hadd : ∀ θ φ, k (θ + φ) = k θ * k φ)
    (hπ : n = 1 → k Real.pi * k Real.pi = 1)
    (hdeg : n = 1 ∨ n = 2) (hp : n = 2 → p = 0)
    (hs : ContDiff ℝ ∞ (fun θ => F (k θ * d)))
    (ht : n = 1 → ∀ a : G, ∃ D, (fun θ => F (k θ * a)) ∈ trigPoly D) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ u, 0 < u.re →
      let J := fun x => cotangentMellinWeight u x * realAngularAmplitude n p k d F (cotangentAngle x)
      Integrable J ∧ T u = gammaReal.denominator ((n : ℂ) * u + (p.val : ℂ)) * ∫ x, J x := by
  let B := realAngularAmplitude n p k d F
  let ε : ℂ := (-1 : ℂ) ^ p.val
  rcases hdeg with hn | hn
  · obtain ⟨D₁, hD₁⟩ := ht hn d
    obtain ⟨D₂, hD₂⟩ := ht hn (k Real.pi * d)
    have hB : B ∈ trigPoly (max D₁ D₂) := by
      have he : B = (2 : ℂ)⁻¹ •
          ((fun θ => F (k θ * d)) + ε • (fun θ => F (k θ * (k Real.pi * d)))) := by
        funext θ
        simp only [B, realAngularAmplitude, ite_eq_left hn, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          div_eq_mul_inv, ε]
        ring
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (trigPoly_mono (le_max_left _ _) hD₁)
        (Submodule.smul_mem _ _ (trigPoly_mono (le_max_right _ _) hD₂)))
    have hpar (θ : ℝ) : B (θ + Real.pi) = ε * B θ := by
      simp only [B, realAngularAmplitude, ite_eq_left hn]
      change (F (k (θ + Real.pi) * d) + ε * F (k (θ + Real.pi) * (k Real.pi * d))) / 2 =
        ε * ((F (k θ * d) + ε * F (k θ * (k Real.pi * d))) / 2)
      rw [hadd, mul_assoc (k θ) (k Real.pi) d, mul_assoc (k θ) (k Real.pi) (k Real.pi * d),
        ← mul_assoc (k Real.pi) (k Real.pi) d, hπ hn, one_mul, ← mul_div_assoc, mul_add,
        ← mul_assoc ε ε, show ε * ε = 1 from halfTurnSign_sq p, one_mul, add_comm]
    simpa only [B, hn, Nat.cast_one, one_mul] using exists_kpLinearCotangentEntire hB p hpar
  · have hs' : ContDiff ℝ ∞ B := by
      simpa only [B, realAngularAmplitude, ite_eq_right (by omega : n ≠ 1)] using hs
    simpa only [B, hn, hp hn, Fin.val_zero, Nat.cast_zero, add_zero, Nat.cast_ofNat] using
      exists_kpQuadraticCotangentEntire hs'

private theorem angularAmplitude_of_halfTurn {G : Type*} [Group G] (n : ℕ) (p : Fin 2)
    (k : ℝ → G) (d : G) (F : G → ℂ) (hadd : ∀ θ φ, k (θ + φ) = k θ * k φ)
    (hturn : n = 1 → ∀ a, F (k Real.pi * a) = (-1 : ℂ) ^ p.val * F a) (θ : ℝ) :
    realAngularAmplitude n p k d F θ = F (k θ * d) := by
  by_cases hn : n = 1
  · have hcomm : k θ * k Real.pi = k Real.pi * k θ := by
      rw [← hadd, add_comm, hadd]
    rw [realAngularAmplitude, ite_eq_left hn, ← mul_assoc, hcomm, mul_assoc, hturn hn,
      ← mul_assoc, halfTurnSign_sq, one_mul]
    ring
  · simp only [realAngularAmplitude, ite_eq_right hn]

private theorem exists_entire_realProfileIntegral
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {G : Type*} [Group G]
    (n : ℕ) (p : Fin 2) (k : ℝ → G) (d : G) (hadd : ∀ θ φ, k (θ + φ) = k θ * k φ)
    (hπ : n = 1 → k Real.pi * k Real.pi = 1)
    (hdeg : n = 1 ∨ n = 2) (hp : n = 2 → p = 0)
    (S : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ S]
    (hs : ∀ F ∈ S, ContDiff ℝ ∞ (fun θ => F (k θ * d)))
    (ht : n = 1 → ∀ a : G, ∀ F ∈ S, ∃ D, (fun θ => F (k θ * a)) ∈ trigPoly D)
    (P : X → Prop) (z : X → ℂ) (hz : Differentiable ℂ z) (hzpos : ∀ ν, P ν → 0 < (z ν).re)
    (F : X → G → ℂ) (hF : ∀ ν, P ν → F ν ∈ S)
    (hturn : n = 1 → ∀ ν, P ν → ∀ a, F ν (k Real.pi * a) = (-1 : ℂ) ^ p.val * F ν a)
    (hcont : ∀ a, ∃ H : X → ℂ, Differentiable ℂ H ∧ ∀ ν, P ν → H ν = F ν a) :
    ∃ H : X → ℂ, Differentiable ℂ H ∧ ∀ ν, P ν →
      H ν = gammaReal.denominator ((n : ℂ) * z ν + (p.val : ℂ)) *
        ∫ x : ℝ, cotangentMellinWeight (z ν) x * F ν (k (cotangentAngle x) * d) := by
  obtain ⟨dim, b, m, e, a, hb, hdec⟩ := InductionStages.exists_decomposition S
  choose H₀ hH₀ hH₀val using hcont
  choose T hT hTv using fun j => exists_entire_angularAmplitude n p k d (b j) hadd hπ hdeg hp
    (hs _ (hb j)) (fun hn a' => ht hn a' _ (hb j))
  let coeff (j : Fin dim) (ν : X) := ∑ l, a j l * H₀ (e j l) ν
  have hc (j : Fin dim) : Differentiable ℂ (coeff j) :=
    Differentiable.fun_sum fun l _ => (hH₀ (e j l)).const_mul (a j l)
  refine ⟨fun ν => ∑ j, coeff j ν * T j (z ν), Differentiable.fun_sum fun j _ =>
    (hc j).mul ((hT j).comp hz), ?_⟩
  intro ν hν
  have he (x : G) : F ν x = ∑ j, coeff j ν * b j x := by
    have hd := congrFun (hdec (F ν) (hF ν hν)) x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, hH₀val _ _ hν] using hd
  have hB (θ : ℝ) : F ν (k θ * d) = ∑ j, coeff j ν * realAngularAmplitude n p k d (b j) θ := by
    rw [← angularAmplitude_of_halfTurn n p k d (F ν) hadd (fun hn => hturn hn ν hν) θ]
    by_cases hn : n = 1
    · simp only [realAngularAmplitude, ite_eq_left hn, he, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp only [realAngularAmplitude, ite_eq_right hn, he]
  let J (j : Fin dim) (x : ℝ) :=
    cotangentMellinWeight (z ν) x * realAngularAmplitude n p k d (b j) (cotangentAngle x)
  have hint (j : Fin dim) : Integrable (J j) := (hTv j (z ν) (hzpos ν hν)).1
  have hlin : (∫ x : ℝ, cotangentMellinWeight (z ν) x * F ν (k (cotangentAngle x) * d)) =
      ∑ j, coeff j ν * ∫ x, J j x := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (hint j).const_mul _]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [hB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [J]
    ring
  rw [hlin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show T j (z ν) = gammaReal.denominator ((n : ℂ) * z ν + (p.val : ℂ)) * ∫ x, J j x from
    (hTv j (z ν) (hzpos ν hν)).2, mul_left_comm]

variable {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (hA : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "W" => (Pᵥ).coveredFactor p
local notation "q" => (Pᵥ).coveredFactorProjection p
local notation "ι" => (W).subtype
local notation "C" => (unitaryCompact ℝ (m + 1)).comap q
local notation "L" => (glUpperUnipotentSplitting n
    (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0) q
    ((Pᵥ).coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
    ((Pᵥ).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
    ((Pᵥ).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))).default.val
local notation "I" => kpCoveredLocalIntertwiningIntegral volume L ι
local notation "R" => kpRealCoveredWeylDenominator (n := n) hv χ

set_option maxHeartbeats 2000000 in
/-- On the common dominant chamber the Tate-regularized integrals at all
covered compact evaluation points extend to entire functions. -/
theorem kpRealCoveredCompactIntertwiningEntire
    (hζ : (primitiveRoots n K).Nonempty) (hp : IsCoveringMap p)
    {η : M →* ℂˣ} {l : Fin (m + 1) → ℝ} (hl : IsKPEisensteinExponent D c η l)
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D c η i j (χ i j))
    {f : E → ℂ} (hfc : Continuous f) (hfs : IsArchimedeanSmooth p f)
    (hfK : IsInfiniteCompactFinite p f)
    (hind : ∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν))
    (g₀ : E) (hg₀ : (Pᵥ).component (p g₀) = 1)
    (s : Equiv.Perm (Fin (m + 1))) (b : W) (hb : q b = (permutation (m + 1) ℝ s)⁻¹) (κ : C) :
    ∃ H : V → ℂ, Differentiable ℂ H ∧
      ∀ ν : V, (∀ i j : Fin (m + 1), i < j → l j + (ν j).re < l i + (ν i).re) →
        H ν = R s ν * I s b (flatBorelFamily p f ν) (ι κ.val * g₀) := by
  let F := flatBorelFamily p f
  let L₀ := L
  let I₀ := kpCoveredLocalIntertwiningIntegral volume L₀ ι
  let chamber (ν : V) := ∀ i j : Fin (m + 1), i < j → l j + (ν j).re < l i + (ν i).re
  change ∃ H : V → ℂ, Differentiable ℂ H ∧ ∀ ν, chamber ν →
    H ν = R s ν * I₀ s b (F ν) (ι κ.val * g₀)
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hq := (Pᵥ).coveredFactorProjection_surjective p hsurj
  have hinj (hn : n = 1) : Function.Injective q := by
    apply (injective_iff_map_eq_one _).mpr
    intro y hy
    have he : y ^ n = 1 := (Pᵥ).coveredFactorProjection_ker_pow p
      (kpNumberFieldAdelicProjection_ker_pow D hA) y hy
    simpa only [hn, pow_one] using he
  have hconv (ν : V) (hν : chamber ν) :
      (∀ u g, F ν (ι (L₀ u) * g) = F ν g) ∧
      ∀ (t : Equiv.Perm (Fin (m + 1))) (a : W), q a = (permutation (m + 1) ℝ t)⁻¹ →
        ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L₀ ι t a (F ν) g)
          (Measure.pi fun _ : InversionRoot t => volume) := by
    have hc := kpRealCoveredIntertwiningConvergence D c hv U
    unfold KPRealCoveredIntertwiningConvergenceStatement at hc
    have hFν : Continuous (F ν) := continuous_flatBorelFamily_apply hp.continuous hfc ν
    exact hc hp.isLocalHomeomorph hA _ (fun i => l i + (ν i).re)
      (hl.twist D c ν) hν (F ν) hFν (hind ν)
  obtain ⟨S, hS, hprofile, hang⟩ := exists_kpRealCompactProfileSpace hv p hp hsurj hfc hfs hfK g₀ hg₀
  let : FiniteDimensional ℂ S := hS
  have hprofiles (t : Equiv.Perm (Fin (m + 1))) (a : W) (ha : q a = (permutation (m + 1) ℝ t)⁻¹)
      (ν : V) (hν : chamber ν) : (fun k : C => I₀ t a (F ν) (ι k.val * g₀)) ∈ S := by
    apply InductionStages.integral_mem (Measure.pi fun _ : InversionRoot t => volume) S
    · intro x
      let u := (inversionCoordinates (F := ℝ) t).symm x
      simpa only [kpCoveredLocalIntertwiningIntegrand, mul_assoc] using
        hprofile ν (ι (a * L₀ ⟨u.val, inversionUnipotent_le_upperUnipotent t u.property⟩))
    · exact fun k => (hconv ν hν).2 t a ha (ι k.val * g₀)
  suffices h : ∀ len (s : Equiv.Perm (Fin (m + 1))), permutationInversionCount (m + 1) s = len →
      ∀ (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ → ∀ κ : C,
      ∃ H : V → ℂ, Differentiable ℂ H ∧ ∀ ν, chamber ν →
        H ν = R s ν * I₀ s b (F ν) (ι κ.val * g₀) from h _ s rfl b hb κ
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro s hlen b hb κ
  by_cases h1 : s = 1
  · subst s
    let y := ι b * (ι κ.val * g₀)
    refine ⟨fun ν => F ν y, (isFlatBorelFamily_flatBorelFamily p f).differentiable y, ?_⟩
    intro ν _
    change F ν y = R 1 ν * kpCoveredLocalIntertwiningIntegral volume L₀ ι 1 b (F ν) (ι κ.val * g₀)
    simp only [kpRealCoveredWeylDenominator, Fintype.prod_empty, one_mul,
      kpCoveredLocalIntertwiningIntegral_one, y]
  obtain ⟨i, j, hij, t, rfl, hlt, hadd⟩ := exists_simpleReflection_mul h1
  let τ := simpleReflection i j
  have ht : permutationInversionCount (m + 1) t < len := hlen ▸ hlt
  obtain ⟨b₁, hb₁⟩ := hq ((permutation (m + 1) ℝ τ)⁻¹)
  let b₂ := b * b₁⁻¹
  have hb₂ : q b₂ = (permutation (m + 1) ℝ t)⁻¹ := by
    change q (b * b₁⁻¹) = _
    rw [map_mul, map_inv, hb, hb₁, inv_inv]
    change ((permutation (m + 1) ℝ (τ * t)) : GeneralLinear (m + 1) ℝ)⁻¹ * _ = _
    rw [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hbprod : b₂ * b₁ = b := by simp [b₂, mul_assoc]
  have hshort := ih _ ht t rfl b₂ hb₂
  have hij' : t.symm i < t.symm j := simple_pullback_lt hij hadd
  let δ := dᵥ(t.symm i, t.symm j)
  let z (ν : V) := δ.exponent / (n : ℂ) + (ν (t.symm i) - ν (t.symm j))
  have hz : Differentiable ℂ z :=
    (differentiable_const _).add ((differentiable_apply _).sub (differentiable_apply _))
  have hzpos (ν : V) (hν : chamber ν) : 0 < (z ν).re := by
    have hβ : δ.exponent.re = (n : ℝ) * (l (t.symm i) - l (t.symm j)) :=
      kpRealRootExponent_re hv (χ (t.symm i) (t.symm j)) D c hl hij'.ne (hχ _ _ hij')
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    change 0 < (δ.exponent / (n : ℂ) + (ν (t.symm i) - ν (t.symm j))).re
    rw [Complex.add_re, ← Complex.ofReal_natCast, Complex.div_ofReal_re, hβ,
      mul_div_cancel_left₀ _ hnpos.ne', Complex.sub_re]
    linarith [hν _ _ hij']
  obtain ⟨k, hkcont, _, hkq, hkadd, hstep⟩ :=
    kpRealCoveredCotangentStep D c hv (χ (t.symm i) (t.symm j)) U hζ hp hA
      t hij hadd b₁ b₂ hb₁ hb₂ η (hχ _ _ hij')
  let kC (θ : ℝ) : C := ⟨k θ, by
    change q (k θ) ∈ unitaryCompact ℝ (m + 1)
    rw [hkq]
    exact blockRotation_mem_unitaryCompact _ _ _⟩
  have hkCc : Continuous kC := hkcont.subtype_mk _
  have hkCadd (θ φ : ℝ) : kC (θ + φ) = kC θ * kC φ := Subtype.ext (hkadd θ φ)
  have hi : (i : ℕ) + 1 < m + 1 := hij ▸ j.isLt
  let d := (k (Real.pi / 2))⁻¹ * b₁
  have hb₁C : b₁ ∈ C := by
    change q b₁ ∈ unitaryCompact ℝ (m + 1)
    rw [hb₁]
    exact (unitaryCompact ℝ (m + 1)).inv_mem (permutation_mem_unitary (m + 1) τ)
  let dκ : C := ⟨d * κ.val,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (kC (Real.pi / 2)).property) hb₁C) κ.property⟩
  have hπ (hn : n = 1) : kC Real.pi * kC Real.pi = 1 := by
    apply Subtype.ext
    apply hinj hn
    change q (k Real.pi * k Real.pi) = q 1
    rw [← hkadd, hkq, ← two_mul, blockRotation_two_pi hi, map_one]
  let G (ν : V) (k : C) := R t ν * I₀ t b₂ (F ν) (ι k.val * g₀)
  have hG (ν : V) (hν : chamber ν) : G ν ∈ S :=
    S.smul_mem (R t ν) (hprofiles t b₂ hb₂ ν hν)
  have hcompare (ν : V) (hν : chamber ν) :=
    hstep ν (F ν) (hind ν) (hconv ν hν).1 (hconv ν hν).2
  have hturn (hn : n = 1) (ν : V) (hν : chamber ν) (a : C) :
      G ν (kC Real.pi * a) = (-1 : ℂ) ^ δ.parity.val * G ν a := by
    have hsign := (hcompare ν hν).2.2 hn (ι a.val * g₀)
    change I₀ t b₂ (F ν) (ι (k Real.pi) * (ι a.val * g₀)) =
      (-1 : ℂ) ^ δ.parity.val * I₀ t b₂ (F ν) (ι a.val * g₀) at hsign
    change R t ν * I₀ t b₂ (F ν) (ι (k Real.pi * a.val) * g₀) = _
    rw [map_mul, mul_assoc, hsign]
    exact mul_left_comm _ _ _
  obtain ⟨H, hH, hHval⟩ := exists_entire_realProfileIntegral n δ.parity kC dκ hkCadd hπ
    (eq_one_or_eq_two_of_isReal hζ hv)
    (fun hn => kpRealRootParity_eq_zero_of_degree_two hv _ D c hn hA (hχ _ _ hij'))
    S (fun a ha => (hang i hi kC hkCc hkq dκ a ha).1)
    (fun hn a F' hF' => (hang i hi kC hkCc hkq a F' hF').2 (hinj hn))
    chamber z hz hzpos G hG hturn hshort
  refine ⟨H, hH, ?_⟩
  intro ν hν
  have harg (θ : ℝ) : ι (kC θ * dκ).val * g₀ = ι (k θ * d) * (ι κ.val * g₀) := by
    change ι (k θ * (d * κ.val)) * g₀ = _
    simp only [map_mul, mul_assoc]
  have hIE : (∫ x : ℝ, cotangentMellinWeight (z ν) x * G ν (kC (cotangentAngle x) * dκ)) =
      R t ν * I₀ (τ * t) b (F ν) (ι κ.val * g₀) := by
    have he := (hcompare ν hν).1 (ι κ.val * g₀)
    change I₀ (τ * t) (b₂ * b₁) (F ν) (ι κ.val * g₀) =
      ∫ x : ℝ, cotangentMellinWeight (z ν) x *
        I₀ t b₂ (F ν) (ι (k (cotangentAngle x) * d) * (ι κ.val * g₀)) at he
    rw [← hbprod, he, ← integral_const_mul]
    simp only [G, harg, mul_left_comm (R t ν)]
  have hD : (δ.lFactor.denominator ((n : ℂ) * (ν (t.symm i) - ν (t.symm j)))) =
      gammaReal.denominator ((n : ℂ) * z ν + (δ.parity.val : ℂ)) := by
    rw [RealCharacterData.lFactor, realTateL, ReciprocalEntire.denominator_shift]
    congr 1
    dsimp only [z]
    rw [mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    ring
  change H ν = R (τ * t) ν * I₀ (τ * t) b (F ν) (ι κ.val * g₀)
  rw [hHval ν hν, hIE, kpRealCoveredWeylDenominator_mul_simple hv χ hij hadd, hD]
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))

private theorem kpRealPositiveDiagonal_power
    (y : Fin (m + 1) → ℝ) (a₀ : Fin (m + 1) → ℝˣ)
    (ha₀ : ∀ i, (a₀ i : ℝ) = Real.exp (y i / (n : ℝ))) :
    Iwasawa.diagonalUnits (a₀ ^ n) = torus y := by
  apply Units.ext
  rw [Iwasawa.diagonalUnits_val, torus_val]
  congr 1
  funext i
  rw [Pi.pow_apply]
  change (a₀ i : ℝ) ^ n = Real.exp (y i)
  rw [ha₀, ← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

set_option maxHeartbeats 1700000 in
/-- The Tate-regularized integral at an arbitrary real evaluation point extends
to an entire function from the common dominant chamber. -/
theorem kpRealCoveredIntertwiningEntire
    (hζ : (primitiveRoots n K).Nonempty) (hp : IsCoveringMap p)
    {η : M →* ℂˣ} {l : Fin (m + 1) → ℝ} (hl : IsKPEisensteinExponent D c η l)
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D c η i j (χ i j))
    {f : E → ℂ} (hfc : Continuous f) (hfs : IsArchimedeanSmooth p f)
    (hfK : IsInfiniteCompactFinite p f)
    (hind : ∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν))
    (g : E) (s : Equiv.Perm (Fin (m + 1))) (b : W) (hb : q b = (permutation (m + 1) ℝ s)⁻¹) :
    ∃ H : V → ℂ, Differentiable ℂ H ∧
      ∀ ν : V, (∀ i j : Fin (m + 1), i < j → l j + (ν j).re < l i + (ν i).re) →
        Integrable (kpCoveredLocalIntertwiningIntegrand L ι s b (flatBorelFamily p f ν) g)
          (Measure.pi fun _ : InversionRoot s => volume) ∧
        H ν = R s ν * I s b (flatBorelFamily p f ν) g := by
  let F := flatBorelFamily p f
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hq := (Pᵥ).coveredFactorProjection_surjective p hsurj
  let hc := (Pᵥ).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D)
  let hk := (Pᵥ).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA)
  let split := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
    q hq hc hk).default
  let I₀ := kpCoveredLocalIntertwiningIntegral volume split.val ι
  let x := (Pᵥ).component (p g)
  let u := npart x
  let y := alpha x
  let a₀ (i : Fin (m + 1)) := Units.mk0 (Real.exp (y i / (n : ℝ))) (Real.exp_pos _).ne'
  let a := a₀ ^ n
  have ha : Iwasawa.diagonalUnits a = torus y :=
    kpRealPositiveDiagonal_power y a₀ (fun _ => rfl)
  obtain ⟨d, hd⟩ := hq (Iwasawa.diagonalUnits a)
  obtain ⟨κ₀, hκ₀⟩ := hq (kpart x).val
  let κ : C := ⟨κ₀, by
    change q κ₀ ∈ unitaryCompact ℝ (m + 1)
    rw [hκ₀]
    exact (kpart x).property⟩
  let z := split.val u * d * κ.val
  have hz : q z = x := by
    change q (split.val u * d * κ₀) = x
    rw [map_mul, map_mul, split.property, hd, ha, hκ₀]
    exact npart_mul_torus_mul_kpart x
  let g₀ := (ι z)⁻¹ * g
  have hg₀ : (Pᵥ).component (p g₀) = 1 := by
    change (Pᵥ).component (p ((ι z)⁻¹ * g)) = 1
    simp only [map_mul, map_inv]
    change (q z)⁻¹ * x = 1
    rw [hz, inv_mul_cancel]
  have hg : g = ι (split.val u) * (ι d * (ι κ.val * g₀)) := by
    calc
      g = ι z * g₀ := (mul_inv_cancel_left _ _).symm
      _ = _ := by simp only [z, map_mul, mul_assoc]
  have hbdiag : q (b * d * b⁻¹) = Iwasawa.diagonalUnits (a ∘ s) := by
    rw [map_mul, map_mul, map_inv, hb, inv_inv, hd,
      NormalizedIntertwining.Archimedean.PositiveIntertwining.permutation_inv_mul_diagonalUnits_mul]
    rfl
  let e : M := ⟨ι (b * d * b⁻¹), by
    change p ((↑(b * d * b⁻¹)) : E) ∈ kpPowerCenterImage K (m + 1) n c
    rw [← (Pᵥ).inclusion_coveredFactorProjection p, hbdiag, (Pᵥ).inclusion_diagonalUnits]
    convert diagonalMatrixUnits_pow_mem_kpPowerCenterImage (n := n) c
      (fun i => (Pᵥ).unitIdele.toMonoidHom (a₀ (s i))) using 2
    funext i
    simp only [Function.comp_apply, a, Pi.pow_apply, map_pow]⟩
  let J := (borelHalfModulus p ⟨e, kpPowerCenterPreimage_le_borelPreimage D c e.property⟩ : ℂ)
  let B (ν : V) := (kpEisensteinTwist D c ν η e : ℂ) * J
  have hB : Differentiable ℂ B := by
    simp only [B, kpEisensteinTwist_apply]
    exact ((differentiable_borelHeightCharacter _).const_mul _).mul_const _
  obtain ⟨H, hH, hHval⟩ :=
    kpRealCoveredCompactIntertwiningEntire hv χ D c U hA hζ hp hl hχ hfc hfs hfK hind g₀ hg₀ s b hb κ
  let jac : ℂ := kpRealInversionJacobian s a
  refine ⟨fun ν => (B ν * jac) * H ν, (hB.mul_const jac).mul hH, ?_⟩
  intro ν hν
  have hconv := kpRealCoveredIntertwiningConvergence D c hv U
  unfold KPRealCoveredIntertwiningConvergenceStatement at hconv
  have hcν := hconv hp.isLocalHomeomorph hA _ (fun i => l i + (ν i).re)
    (hl.twist D c ν) hν (F ν) (continuous_flatBorelFamily_apply hp.continuous hfc ν) (hind ν)
  refine ⟨hcν.2 s b hb g, ?_⟩
  have hlaw := kpRealCoveredBorelLaw (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0) hq hc hk ι
  unfold KPRealCoveredBorelLawStatement at hlaw
  have hcov := hlaw (F ν) hcν.1 hcν.2 s b hb
  have hdiag (g' : E) : F ν (ι (b * d * b⁻¹) * g') = B ν * F ν g' := (hind ν).1 e g'
  have hgν : I₀ s b (F ν) g = B ν * jac * I₀ s b (F ν) (ι κ.val * g₀) := by
    calc
      _ = I₀ s b (F ν) (ι d * (ι κ.val * g₀)) := by
        conv_lhs => rw [hg]
        exact hcov.1 u _
      _ = _ := hcov.2 a d hd (B ν) hdiag (ι κ.val * g₀)
  change B ν * jac * H ν = R s ν * I₀ s b (F ν) g
  have hval := hHval ν hν
  change H ν = R s ν * I₀ s b (F ν) (ι κ.val * g₀) at hval
  rw [hgν, hval, mul_left_comm (R s ν)]

end Langlands.KazhdanPatterson
