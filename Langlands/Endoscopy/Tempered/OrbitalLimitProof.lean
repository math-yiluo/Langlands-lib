import Langlands.Endoscopy.Tempered.OrbitalLimitStatement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Isolating the regular limit by successive differences of dilations -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.Distribution MulAction Filter

namespace OrbitalLimit

variable {Y : Type*} [TopologicalSpace Y] {I O : Type*}
  (D : CharacterGerm I Y O) (R : ℕ → Distribution Y)

private def eventualKernel : Submodule ℂ (SchwartzBruhat Y) where
  carrier := {f | ∀ᶠ n in atTop, R n f = 0}
  zero_mem' := Eventually.of_forall fun n => map_zero _
  add_mem' {f g} hf hg := (hf.and hg).mono fun n h => by rw [map_add, h.1, h.2, add_zero]
  smul_mem' c f hf := hf.mono fun n h => by rw [map_smul, h, smul_zero]

private theorem vanish (G : Type*) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (N : Set Y) (hN : D.FiniteCone G N) (hR : Concentrates G N R)
    (φ : SchwartzBruhat Y) (hr : ∀ r, D.regular r φ = 0) (hb : ∀ b, D.lower b φ = 0) :
    ∀ᶠ n in atTop, R n φ = 0 := by
  obtain ⟨hclosed, s, L, hcover, hL⟩ := hN
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (eventualKernel R) φ).mp
  intro E hE
  have ha := (Submodule.mem_dualAnnihilator E).mp hE
  have hsup : E ∈ supportedOn N := by
    intro f hf
    apply ha
    have hd : Disjoint (Function.support f) N :=
      Set.disjoint_left.mpr fun x hx h => hx (hf x h)
    apply (hR.2 _ (Hecke.TestFunction.isCompact_support f) hd).mono
    exact fun n hn => hn f fun _ hx => Function.notMem_support.mp hx
  have hinv (g : G) : pushforward (Homeomorph.smul g) E = E := by
    ext f
    rw [pushforward_apply, ← sub_eq_zero, ← map_sub]
    apply ha
    apply Eventually.of_forall
    intro n
    rw [map_sub, ← pushforward_apply, hR.1, sub_self]
  have hspan := finiteOrbitDistributionSpanning G Y N s L hclosed hcover
    (fun x hx => (hL x hx).2) E hsup hinv
  let ev := Module.Dual.eval ℂ (SchwartzBruhat Y) φ
  have hk : Submodule.span ℂ (L '' (s : Set Y)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change L x φ = 0
    rcases (hL x hx).1 with ⟨r, h⟩ | ⟨b, h⟩
    · rw [← h, hr]
    · rw [← h, hb]
  exact LinearMap.mem_ker.mp (hk hspan)

private theorem geometric (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ < 1)
    (h : ∀ᶠ n in atTop, a (n + 1) = z * a n) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  have he (k : ℕ) : a (k + m) = z ^ k * a m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, hm (k + m) (Nat.le_add_left _ _), ih, pow_succ', mul_assoc]
  apply (tendsto_add_atTop_iff_nat m).mp
  simp_rw [he]
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).mul_const (a m)

private theorem decay (σ : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y) (c : D.K → ℂ)
    (hv : ∀ φ, (∀ r, D.regular r φ = 0) → (∀ b, D.lower b φ = 0) →
      ∀ᶠ n in atTop, R n φ = 0)
    (hstep : ∀ n φ, R (n + 1) φ = R n (σ φ))
    (hreg : ∀ r φ, D.regular r (σ φ) = D.regular r φ)
    (hlow : ∀ b, ‖c b‖ < 1 ∧ ∀ φ, D.lower b (σ φ) = c b * D.lower b φ)
    (S : Finset D.K) (φ : SchwartzBruhat Y) (hr : ∀ r, D.regular r φ = 0)
    (hb : ∀ b ∉ S, D.lower b φ = 0) : Tendsto (fun n => R n φ) atTop (𝓝 0) := by
  classical
  induction S using Finset.strongInductionOn generalizing φ with
  | _ S ih =>
    have reg (i : D.K) (r : O) : D.regular r (σ φ - c i • φ) = 0 := by
      rw [map_sub, map_smul, hreg, hr, smul_zero, sub_zero]
    have low (i b : D.K) : D.lower b (σ φ - c i • φ) =
        (c b - c i) * D.lower b φ := by
      rw [map_sub, map_smul, (hlow b).2, smul_eq_mul, sub_mul]
    rcases S.eq_empty_or_nonempty with hS | ⟨i, hi⟩
    · exact tendsto_const_nhds.congr' ((hv φ hr (fun b => hb b (by simp [hS]))).mono
        fun n hn => hn.symm)
    by_cases hall : ∀ j ∈ S, c j = c i
    · have hzero (b : D.K) : D.lower b (σ φ - c i • φ) = 0 := by
        rw [low]
        by_cases h : b ∈ S
        · rw [hall b h, sub_self, zero_mul]
        · rw [hb b h, mul_zero]
      apply geometric _ (c i) (hlow i).1
      filter_upwards [hv _ (reg i) hzero] with n hn
      rw [hstep]
      simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hn
    push Not at hall
    obtain ⟨j, hj, hji⟩ := hall
    have ht (b : D.K) (h : b ∈ S) :
        Tendsto (fun n => R n (σ φ - c b • φ)) atTop (𝓝 0) := by
      apply ih _ (Finset.erase_ssubset h) _ (reg b)
      intro k hk
      rw [low]
      by_cases hkb : k = b
      · rw [hkb, sub_self, zero_mul]
      · rw [hb k (fun h' => hk (Finset.mem_erase.mpr ⟨hkb, h'⟩)), mul_zero]
    have hsub := ((ht i hi).sub (ht j hj)).div_const (c j - c i)
    rw [sub_self, zero_div] at hsub
    apply hsub.congr'
    apply Eventually.of_forall
    intro n
    simp only [map_sub, map_smul, smul_eq_mul]
    apply (div_eq_iff (sub_ne_zero.mpr hji)).mpr
    ring

end OrbitalLimit

universe g y i o k

/-- Concentration and finite orbit spanning show that a test killed by every
regular and lower term is eventually killed by `R n`. Differences of shifts
then remove the lower terms, and the regular part is read off on the
isolating tests. -/
theorem orbitalLimit : OrbitalLimitStatement.{g,y,i,o,k} := by
  classical
  intro G _ _ _ _ _ Y _ _ _ _ _ _ I O _ D N R σ c Δ hN hR hstep hreg hlow htest φ
  choose f hf hrest hlim using htest
  let ψ := φ - ∑ r, D.regular r φ • f r
  have hψ (r : O) : D.regular r ψ = 0 := by
    unfold ψ
    rw [map_sub, map_sum, Finset.sum_eq_single r]
    · rw [map_smul, hf, smul_eq_mul, mul_one, sub_self]
    · intro s _ hsr
      rw [map_smul, hrest s r (Ne.symm hsr), smul_zero]
    · simp
  have hz := OrbitalLimit.decay D R σ c (OrbitalLimit.vanish D R G N hN hR)
    hstep hreg hlow Finset.univ ψ hψ (fun b h => (h (Finset.mem_univ b)).elim)
  have hsum := tendsto_finsetSum Finset.univ fun r _ => (hlim r).mul_const (D.regular r φ)
  have h := hz.add hsum
  rw [zero_add] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  simp only [ψ, map_sub, map_sum, map_smul, smul_eq_mul, mul_comm (R n _), sub_add_cancel]

end Langlands.Endoscopy.Tempered
