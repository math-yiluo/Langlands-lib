import Langlands.Global.RankinSelberg.RealAffineBlockTaylor
import Langlands.Representation.Archimedean.RealStandardNontrivialProof
import Langlands.Representation.Archimedean.WeakTaylorNormalization

/-! # Normalization of reciprocal affine standard intertwiners -/

noncomputable section

open Filter Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator Topology TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open InductionStages RealAffineBlockCrossing RealAffineCharacterCrossing
open RealBlockMultiplierAnalytic RealExponentDeformation
open WeakTaylorAffineIntertwiner DerivativeSmoothVectors

variable {r : ℕ} {bs cs : List (RealBlock × ℂ)}

local notation "N" => r + 1
local notation:max "V" b:max => markedKF N b

private theorem weakTaylor_coefficients_of_scalar_composite
    {T : ℂ → V bs →ₗ[ℂ] V cs} {S : ℂ → V cs →ₗ[ℂ] V bs}
    {A : ℕ → V bs →ₗ[ℂ] V cs} {B : ℕ → V cs →ₗ[ℂ] V bs} {k : ℕ}
    (hT : ∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) (hA : HasWeakTaylorCoefficients T A)
    (hS : ∀ f, IsWeaklyAnalyticAt (fun z => S z f) 0) (hB : HasWeakTaylorCoefficients S B)
    (hK : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k f, T z (kRep N (bs.map Prod.fst) k f) =
      kRep N (cs.map Prod.fst) k (T z f))
    (hP : ∀ᶠ z in 𝓝 (0 : ℂ), (S z).comp (T z) = (z ^ k) • LinearMap.id) :
    cauchyCoefficient A B = fun d => if d = k then LinearMap.id else 0 := by
  obtain ⟨_, hc⟩ := weakTaylorComposition T S A B hT hA hS hB (HasSmoothTaylor.eventually_finiteDimensional hK)
  exact (hc.congr hP).unique (hasWeakTaylorCoefficients_monomial LinearMap.id k)

private theorem inv_pow_mul_pow {z : ℂ} (hz : z ≠ 0) {q k : ℕ} (hq : q ≤ k) :
    (z ^ q)⁻¹ * z ^ k = z ^ (k - q) := by
  rw [show z ^ k = z ^ q * z ^ (k - q) by rw [← pow_add, Nat.add_sub_of_le hq],
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero q hz), one_mul]

private theorem leading_affine {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {T : ℂ → V₁ →ₗ[ℂ] V₂} {A : ℕ → V₁ →ₗ[ℂ] V₂} {q : ℕ}
    (L M : Module.End ℂ V₁) (L' M' : Module.End ℂ V₂)
    (hT : ∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) (hA : HasWeakTaylorCoefficients T A)
    (hz : ∀ d < q, A d = 0)
    (h : ∀ f, ∀ᶠ z in 𝓝 (0 : ℂ), T z (L f + z • M f) = L' (T z f) + z • M' (T z f))
    (f : V₁) : A q (L f) = L' (A q f) := by
  have he := weakTaylorAffineIntertwiner T A L M L' M' hT hA h q f
  by_cases hq : q = 0
  · simpa only [hq, ↓reduceIte, add_zero] using he
  · simpa only [ite_eq_right hq, hz (q - 1) (by omega), LinearMap.zero_apply, map_zero, add_zero] using he

private theorem eventually_eq_monomial_of_ne_zero {T : ℂ → V bs →ₗ[ℂ] V bs} {k : ℕ}
    (hT : ∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → T z = (z ^ k) • LinearMap.id) :
    ∀ᶠ z in 𝓝 (0 : ℂ), T z = (z ^ k) • LinearMap.id := by
  have h0 : T 0 = ((0 : ℂ) ^ k) • LinearMap.id := by
    ext f : 1
    apply Module.eval_apply_injective ℂ
    ext ℓ
    have hA := (hT f ℓ).continuousAt.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
    have hB : ContinuousWithinAt (fun z : ℂ => z ^ k * ℓ f) ({0} : Set ℂ)ᶜ 0 :=
      (show ContinuousAt (fun z : ℂ => z ^ k * ℓ f) 0 by fun_prop).continuousWithinAt
    have he : (fun z => ℓ (T z f)) =ᶠ[𝓝[≠] (0 : ℂ)] fun z => z ^ k * ℓ f := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz₀
      rw [hz (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz₀),
        LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
    change ℓ (T 0 f) = ℓ (((0 : ℂ) ^ k • LinearMap.id : V bs →ₗ[ℂ] V bs) f)
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
    exact tendsto_nhds_unique_of_eventuallyEq hA hB he
  filter_upwards [h] with z hz
  rcases eq_or_ne z 0 with rfl | hz₀
  · exact h0
  · exact hz hz₀

/-- A reciprocal affine family can be normalized so its special forward map
is nonzero, with the continuous coefficient maps on both smooth carriers. -/
def RealNormalizedAffineReversalStatement (r : ℕ) : Prop :=
  ∀ {bs cs : List (RealBlock × ℂ)} (w : BlockWord (r + 1) bs cs),
    ∃ (T : ℂ → markedKF (r + 1) bs →ₗ[ℂ] markedKF (r + 1) cs) (k : ℕ),
      T 0 ≠ 0 ∧ HasSmoothTaylor (r := r) T ∧ HasSmoothTaylor (r := r) w.backward ∧
        IsAffineReciprocal w.source_rank w.target_rank T w.backward k

set_option maxHeartbeats 1000000 in
theorem realNormalizedAffineReversal : RealNormalizedAffineReversalStatement r := by
  classical
  intro bs cs w
  let F := w.forward
  let S := w.backward
  obtain ⟨hF, hS₀⟩ := realAffineBlockTaylor (r := r) w
  obtain ⟨A, C, hFan, hA, hC⟩ := hF
  obtain ⟨B, E, hSan, hB, hE⟩ := hS₀
  have h := w.isAffineReciprocal
  have hAprod := weakTaylor_coefficients_of_scalar_composite hFan hA hSan hB
    (h.mono fun _ hz => hz.1) (h.mono fun _ hz => hz.2.2.2.2.1)
  have hExists : ∃ j, j ≤ w.order ∧ A j ≠ 0 := by
    by_contra! hzero
    let _ : Nontrivial (V bs) := realStandardNontrivial N (bs.map Prod.fst) w.source_rank
    have hId : (LinearMap.id : V bs →ₗ[ℂ] V bs) ≠ 0 := by
      intro he
      obtain ⟨f, hf⟩ := exists_ne (0 : V bs)
      exact hf (LinearMap.congr_fun he f)
    apply hId
    calc
      LinearMap.id = cauchyCoefficient A B w.order := by simp only [hAprod, ↓reduceIte]
      _ = 0 := by
        unfold cauchyCoefficient
        exact Finset.sum_eq_zero fun j hj => by
          rw [hzero j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), LinearMap.comp_zero]
  let q := Nat.find hExists
  obtain ⟨hq, hq₀⟩ : q ≤ w.order ∧ A q ≠ 0 := Nat.find_spec hExists
  have hlow (d : ℕ) (hd : d < q) : A d = 0 := by
    by_contra hne
    have hmin := Nat.find_min' hExists ⟨(Nat.le_of_lt hd).trans hq, hne⟩
    omega
  let T := divideParameterPower F (A q) q
  obtain ⟨hTan, hTcoef⟩ := weakTaylorNormalization F A q hFan hA hlow
  have hK : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k f, T z (kRep N (bs.map Prod.fst) k f) =
      kRep N (cs.map Prod.fst) k (T z f) := by
    filter_upwards [h] with z hz k f
    by_cases hz₀ : z = 0
    · subst z
      have hk v := (h.mono fun z hRec => hRec.1 k v)
      have hzero := weakTaylorAffineIntertwiner F A (kRep N (bs.map Prod.fst) k) 0
        (kRep N (cs.map Prod.fst) k) 0 hFan hA (fun f => by
          simpa only [LinearMap.zero_apply, smul_zero, add_zero] using hk f) q f
      simpa only [T, divideParameterPower, ite_eq_left (rfl : (0 : ℂ) = 0), ↓reduceIte,
        LinearMap.zero_apply, map_zero, ite_self, add_zero] using hzero
    · simp only [T, divideParameterPower, ite_eq_right hz₀, LinearMap.smul_apply, map_smul]
      exact congrArg ((z ^ q)⁻¹ • ·) (hz.1 k f)
  have hL : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ X f, T z (markedLie w.source_rank z X f) =
      markedLie w.target_rank z X (T z f) := by
    filter_upwards [h] with z hz X f
    by_cases hz₀ : z = 0
    · subst z
      let D₁ := realStandardLie N (bs.map Prod.fst) (1 ⊗ₜ X)
      let D₂ := realStandardLie N (cs.map Prod.fst) (1 ⊗ₜ X)
      let I₁ := lieIncrement (isExponentShift_shiftedBlocks bs w.source_rank 1) X
      let I₂ := lieIncrement (isExponentShift_shiftedBlocks cs w.target_rank 1) X
      have hf v : ∀ᶠ z in 𝓝 (0 : ℂ), F z (D₁ v + z • I₁ v) = D₂ (F z v) + z • I₂ (F z v) :=
        h.mono fun z hh => hh.2.2.1 X v
      have hzero := leading_affine D₁ I₁ D₂ I₂ hFan hA hlow hf f
      simpa only [T, divideParameterPower, ite_eq_left (rfl : (0 : ℂ) = 0), ↓reduceIte,
        markedLie, affineLie, LinearMap.add_apply, LinearMap.smul_apply, zero_smul, add_zero] using hzero
    · simp only [T, divideParameterPower, ite_eq_right hz₀, LinearMap.smul_apply, map_smul]
      exact congrArg ((z ^ q)⁻¹ • ·) (hz.2.2.1 X f)
  have hST : ∀ᶠ z in 𝓝 (0 : ℂ), (S z).comp (T z) = (z ^ (w.order - q)) • LinearMap.id := by
    apply eventually_eq_monomial_of_ne_zero
    · exact (weakTaylorComposition T S _ _ hTan hTcoef hSan hB
        (HasSmoothTaylor.eventually_finiteDimensional hK)).1
    · filter_upwards [h] with z hz hz₀
      ext f : 1
      have hp := LinearMap.congr_fun hz.2.2.2.2.1 f
      change S z (F z f) = z ^ w.order • f at hp
      simp only [T, divideParameterPower, ite_eq_right hz₀, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, hp, smul_smul, inv_pow_mul_pow hz₀ hq]
  have hTS : ∀ᶠ z in 𝓝 (0 : ℂ), (T z).comp (S z) = (z ^ (w.order - q)) • LinearMap.id := by
    apply eventually_eq_monomial_of_ne_zero
    · exact (weakTaylorComposition S T _ _ hSan hB hTan hTcoef
        (HasSmoothTaylor.eventually_finiteDimensional (h.mono fun _ hz => hz.2.1))).1
    · filter_upwards [h] with z hz hz₀
      ext f : 1
      have hp := LinearMap.congr_fun hz.2.2.2.2.2 f
      change F z (S z f) = z ^ w.order • f at hp
      simp only [T, divideParameterPower, ite_eq_right hz₀, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hp, smul_smul, inv_pow_mul_pow hz₀ hq]
  refine ⟨T, w.order - q, ?_, ⟨fun d => A (q + d), fun d => C (q + d), hTan, hTcoef, fun d => hC (q + d)⟩,
    ⟨B, E, hSan, hB, hE⟩, ?_⟩
  · simpa only [T, divideParameterPower, ite_eq_left (rfl : (0 : ℂ) = 0), ↓reduceIte] using hq₀
  · filter_upwards [h, hK, hL, hST, hTS] with z hz hk hl hst hts
    exact ⟨hk, hz.2.1, hl, hz.2.2.2.1, hst, hts⟩

section SmoothCauchy

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

local notation:max "D" b:max => DerivativeSmoothVectors (matrixModel ℝ N)
  (RealStandardCompactBanach.representation (n := N) (List.map Prod.fst b))

/-- A scalar composite of weak Taylor families yields the monomial Cauchy
identity of their continuous maps on all genuine smooth vectors. -/
theorem smoothCauchy_of_scalar_composite
    {T : ℂ → V bs →ₗ[ℂ] V cs} {S : ℂ → V cs →ₗ[ℂ] V bs}
    {A : ℕ → V bs →ₗ[ℂ] V cs} {B : ℕ → V cs →ₗ[ℂ] V bs}
    {C : ℕ → D bs →L[ℂ] D cs} {E : ℕ → D cs →L[ℂ] D bs} {k : ℕ}
    (hT : ∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) (hA : HasWeakTaylorCoefficients T A)
    (hS : ∀ f, IsWeaklyAnalyticAt (fun z => S z f) 0) (hB : HasWeakTaylorCoefficients S B)
    (hC : ∀ d f, C d (ofCompactFinite (bs.map Prod.fst) f) = ofCompactFinite (cs.map Prod.fst) (A d f))
    (hE : ∀ d f, E d (ofCompactFinite (cs.map Prod.fst) f) = ofCompactFinite (bs.map Prod.fst) (B d f))
    (hK : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k f, T z (kRep N (bs.map Prod.fst) k f) =
      kRep N (cs.map Prod.fst) k (T z f))
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), (S z).comp (T z) = (z ^ k) • LinearMap.id) :
    ∀ d (x : D bs), (∑ a ∈ Finset.range (d + 1), E (d - a) (C a x)) = if d = k then x else 0 := by
  have hprod := weakTaylor_coefficients_of_scalar_composite hT hA hS hB hK h
  intro d x
  let L : D bs →L[ℂ] D bs := ∑ a ∈ Finset.range (d + 1), (E (d - a)).comp (C a)
  let M : D bs →L[ℂ] D bs := if d = k then ContinuousLinearMap.id ℂ (D bs) else 0
  have hM (y : D bs) : M y = if d = k then y else 0 := by
    by_cases hd : d = k
    · simp only [M, hd, ↓reduceIte, ContinuousLinearMap.id_apply]
    · simp only [M, ite_eq_right hd, _root_.zero_apply]
  have hLM := (denseRange_compactFiniteEquiv (r := r) (bs.map Prod.fst)).equalizer L.continuous M.continuous
    (funext fun f => by
      change L (ofCompactFinite (bs.map Prod.fst) f) = M (ofCompactFinite (bs.map Prod.fst) f)
      have hLa : L (ofCompactFinite (bs.map Prod.fst) f) =
          ofCompactFinite (bs.map Prod.fst) (cauchyCoefficient A B d f) := by
        simp only [L, cauchyCoefficient, _root_.sum_apply, ContinuousLinearMap.comp_apply,
          LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
        apply Finset.sum_congr rfl
        intro a _
        change E (d - a) (C a (ofCompactFinite (bs.map Prod.fst) f)) =
          ofCompactFinite (bs.map Prod.fst) (B (d - a) (A a f))
        rw [hC, hE]
      rw [hLa, hprod, hM]
      by_cases hd : d = k
      · simp only [hd, ↓reduceIte, LinearMap.id_apply]
      · simp only [ite_eq_right hd, LinearMap.zero_apply, map_zero])
  have hx := congrFun hLM x
  simpa only [L, _root_.sum_apply, ContinuousLinearMap.comp_apply, hM] using hx

end SmoothCauchy

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
