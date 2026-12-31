import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison
import Langlands.Endoscopy.GenericIntertwining.GalleryRestriction

/-! # Periods of a same-Levi integral from its Iwasawa heights -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ι : Type w} [Fintype ι] {H : M →* _root_.Multiplicative (ι → ℤ)}
  {ρ : Representation ℂ M V} {q : ℝ} {s t : ι → ℂ}

namespace LeviParabolic

/-- The parameter difference `δ` annihilates the Iwasawa heights of the
target radical, computed with respect to the source parabolic. -/
def AnnihilatesHeights (P Q : LeviParabolic M) (K : Subgroup G)
    (H : M →* Multiplicative (ι → ℤ)) (δ : ι → ℂ) : Prop :=
  ∀ n : Q.N, ∃ p : P.P, ∃ k ∈ K, (n : G) = (p : G) * k ∧
    (∑ i, δ i * ((H (P.toParabolic.split.projection p)).toAdd i : ℂ)) = 0

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem AnnihilatesHeights.smul {δ : ι → ℂ} (h : P.AnnihilatesHeights Q K H δ) (z : ℂ) :
    P.AnnihilatesHeights Q K H (z • δ) := by
  intro n
  obtain ⟨p, k, hk, e, hδ⟩ := h n
  refine ⟨p, k, hk, e, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hδ, mul_zero]

theorem AnnihilatesHeights.eval (h : P.AnnihilatesHeights Q K H (s - t))
    {f : ∀ a, P.toParabolic.sections (unramifiedTwist ρ H q a)}
    (hf : P.Flat K (unramifiedTwist ρ H q) f) (n : Q.N) {k : G} (hk : k ∈ K) :
    P.toParabolic.eval _ (f s) ((n : G) * k) =
      P.toParabolic.eval _ (f t) ((n : G) * k) := by
  obtain ⟨p, u, hu, e, hδ⟩ := h n
  rw [e, mul_assoc, hf.eval_mul_unramified s t p (K.mul_mem hu hk)]
  simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, hδ,
    neg_zero, zero_mul, Complex.exp_zero, one_smul]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem integral_untwist {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → V} {x : V} (hH : IsOpen (H.ker : Set M))
    (hi : HarmonicAnalysis.SmoothWeakIntegral.HasIntegral (unramifiedTwist ρ H q s) μ f x) :
    HarmonicAnalysis.SmoothWeakIntegral.HasIntegral ρ μ f x := by
  intro ℓ
  apply hi ⟨ℓ.val, ?_⟩
  obtain ⟨U, hU⟩ := ℓ.property
  let L : OpenSubgroup M := ⟨H.ker, hH⟩
  refine ⟨U ⊓ L, ?_⟩
  intro m
  have hm : H (m.val)⁻¹ = 1 := H.ker.inv_mem m.property.2
  have hχ : unramifiedCharacter H q s m.val⁻¹ = 1 := by
    rw [unramifiedCharacter_congr H H q s (m' := 1) (hm.trans (map_one H).symm), map_one]
  apply LinearMap.ext
  intro v
  change ℓ.val ((unramifiedCharacter H q s m.val⁻¹ : ℂ) • ρ m.val⁻¹ v) = ℓ.val v
  rw [hχ, Units.val_one, one_smul]
  exact LinearMap.congr_fun (hU ⟨m.val, m.property.1⟩) v

theorem AnnihilatesHeights.integral (h : P.AnnihilatesHeights Q K H (s - t))
    (hM : IsClosed (M : Set G)) (hH : IsOpen (H.ker : Set M)) (hρ : IsSmooth ρ)
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] {μ : Measure (WeylQuotient P.N Q.N 1)}
    {A : ∀ a, (P.toParabolic.ind (unramifiedTwist ρ H q a)).IntertwiningMap
      (Q.toParabolic.ind (unramifiedTwist ρ H q a))}
    (hs : P.Realizes Q (unramifiedTwist ρ H q s) μ (A s))
    (ht : P.Realizes Q (unramifiedTwist ρ H q t) μ (A t))
    {f : ∀ a, P.toParabolic.sections (unramifiedTwist ρ H q a)}
    (hf : P.Flat K (unramifiedTwist ρ H q) f) {k : G} (hk : k ∈ K) :
    Q.toParabolic.eval _ (A s (f s)) k = Q.toParabolic.eval _ (A t (f t)) k := by
  obtain ⟨F, hF, hi⟩ := hs (f s) k
  obtain ⟨B, hB, hj⟩ := ht (f t) k
  have e : F = B := by
    funext x
    induction x using Quotient.inductionOn with
    | _ n =>
      rw [hF, hB, inv_one, one_mul]
      exact h.eval hf n hk
  rw [e] at hi
  exact (integral_untwist hH hi).unique (Plancherel.StandardIntertwining.compactCofinal hM)
    hρ (integral_untwist hH hj)

end LeviParabolic

open Set

private theorem continue_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A D F : E → ℂ} {U : Set E} {a s t : E}
    (hA : AnalyticOnNhd ℂ A univ) (hD : AnalyticOnNhd ℂ D univ)
    (hF : ∀ u, D u ≠ 0 → A u = D u * F u)
    (ho : IsOpen U) (ha : a ∈ U) (hda : D a ≠ 0) (hs : D s ≠ 0) (ht : D t ≠ 0)
    (he : ∀ x ∈ U, ∀ y ∈ U, ∀ z : ℂ, x - y = z • (s - t) → F x = F y) :
    F s = F t := by
  let L (x : E) (z : ℂ) := a + z • (x - a)
  have hL (x : E) : AnalyticOnNhd ℂ (L x) univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₀ (x : E) : L x 0 = a := by simp [L]
  have h₁ (x : E) : L x 1 = x := by simp [L]
  have hnear (x : E) : ∀ᶠ z in 𝓝 (0 : ℂ), L x z ∈ U ∧ D (L x z) ≠ 0 := by
    have hn : IsOpen {x | D x ≠ 0} :=
      isOpen_ne_fun (continuousOn_univ.mp hD.continuousOn) continuous_const
    exact (hL x 0 (mem_univ _)).continuousAt.eventually
      ((ho.inter hn).eventually_mem (show L x 0 ∈ U ∩ {u | D u ≠ 0} by
        rw [h₀]
        exact ⟨ha, hda⟩))
  have hAL (x : E) := hA.comp (hL x) (mapsTo_univ _ _)
  have hDL (x : E) := hD.comp (hL x) (mapsTo_univ _ _)
  have e := ((hDL t).mul (hAL s)).eqOn_of_preconnected_of_eventuallyEq
    ((hDL s).mul (hAL t)) isPreconnected_univ (mem_univ 0) (by
      filter_upwards [hnear s, hnear t] with z hx hy
      have hd : L s z - L t z = z • (s - t) := by
        simp only [L, smul_sub]
        abel
      simp only [Function.comp_apply, hF _ hx.2, hF _ hy.2,
        he _ hx.1 _ hy.1 z hd, mul_left_comm (D (L t z)) (D (L s z))]) (mem_univ 1)
  simp only [Function.comp_apply, h₁, hF s hs, hF t ht, mul_left_comm (D t) (D s)] at e
  exact mul_left_cancel₀ ht (mul_left_cancel₀ hs e)

/-- On the complement of one entire denominator the compact restrictions of
the continued integral on flat inputs are invariant under all differences
annihilating the source heights of the target radical. The same denominator
controls restriction to curves. -/
theorem SameLeviFamily.MeromorphicOn.height_periods
    {S : Set (LeviParabolic M)}
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    {μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)}
    {J : ∀ u, SameLeviFamily M (unramifiedTwist ρ H q u)}
    (hm : SameLeviFamily.MeromorphicOn K S (unramifiedTwist ρ H q) J)
    (hr : SameLeviFamily.RealizesOn S (unramifiedTwist ρ H q) μ J)
    (hp : P ∈ S) (hq : Q ∈ S)
    (hM : IsClosed (M : Set G)) (hH : IsOpen (H.ker : Set M)) (hρ : IsSmooth ρ) :
    ∃ D : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ D univ ∧ (∃ a, D a ≠ 0) ∧
      (∀ σ : ℂ → ι → ℂ, (∀ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) ≠ 0) →
        P.AlongCurve Q K (unramifiedTwist ρ H q) σ (fun u => J u P Q)) ∧
      ∀ s t, D s ≠ 0 → D t ≠ 0 → P.AnnihilatesHeights Q K H (s - t) →
        ∀ f : ∀ u, P.toParabolic.sections (unramifiedTwist ρ H q u),
          P.Flat K (unramifiedTwist ρ H q) f → ∀ k ∈ K,
            Q.toParabolic.eval _ (J s P Q (f s)) k =
              Q.toParabolic.eval _ (J t P Q (f t)) k := by
  obtain ⟨D, hD, hn, hex⟩ := hm P hp Q hq
  refine ⟨D, hD, hn, fun _ h => ⟨D, hD, h, hex⟩, ?_⟩
  obtain ⟨U, ho, hu, hU⟩ := hr P hp Q hq
  obtain ⟨a, ha, hda⟩ := exists_mem_ne_zero_of_analyticOnNhd_univ hD hn ho hu
  intro s t hs ht h f hf k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  obtain ⟨n, b, v, hb, hv, e⟩ := hex f hf
  let A (u : ι → ℂ) := ∑ i, b i u * ℓ (Q.toParabolic.eval _ (v i 0) k)
  have hA : AnalyticOnNhd ℂ A univ :=
    fun u hu => Finset.analyticAt_fun_sum _ fun i _ => (hb i u hu).mul analyticAt_const
  refine continue_period (F := fun u => ℓ (Q.toParabolic.eval _ (J u P Q (f u)) k))
    hA hD ?_ ho ha hda hs ht ?_
  · intro u hu
    rw [← smul_eq_mul (D u), ← map_smul]
    change _ = ℓ (Q.toParabolic.eval _ (D u • J u P Q (f u)) k)
    rw [e u hu, Parabolic.eval_sum_smul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, hv i 0 u k hk]
  · intro x hx y hy z hz
    have hxy := h.smul z
    rw [← hz] at hxy
    have hx' := hU x hx
    have hy' := hU y hy
    have hi := LeviParabolic.AnnihilatesHeights.integral (A := fun u => J u P Q)
      hxy hM hH hρ hx' hy' hf hk
    exact congrArg ℓ hi

end Langlands.Endoscopy.GenericIntertwining
