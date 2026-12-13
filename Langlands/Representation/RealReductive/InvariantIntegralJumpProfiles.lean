import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityStatement

/-! # Paired elliptic and split profiles under differentiation -/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Langlands.RealReductive.Jump
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => E × ℝ

private def q (ε : ℝ) (p : P) : P := (p.1, ε * p.2 ^ 2)
private def branch (ε : ℝ) (j : ℂ) (D B : P → ℂ) (p : P) : ℂ :=
  D (q ε p) + j * p.2 * B (q ε p)

private def d (F : P → ℂ) (v p : P) := fderiv ℝ F p v

private theorem hd {F : P → ℂ} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) F 0) (v : P) :
    ContDiffAt ℝ n (d F v) 0 := by
  exact (h.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

private theorem along (ε : ℝ) (p v : P) {F : P → ℂ} (h : DifferentiableAt ℝ F (q ε p)) :
    HasDerivAt (fun t : ℝ => F (q ε (p + t • v)))
      (d F (v.1, 0) (q ε p) + ↑(ε * (2 * p.2 * v.2)) * d F (0, 1) (q ε p)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => p.2 + t * v.2) v.2 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const v.2).const_add p.2)
  have hx : HasDerivAt (fun t : ℝ => p.1 + t • v.1) v.1 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v.1).const_add p.1)
  have hq : HasDerivAt (fun t : ℝ => q ε (p + t • v)) (v.1, ε * (2 * p.2 * v.2)) 0 := by
    simpa [q, Pi.pow_def] using hx.prodMk ((ht.pow 2).const_mul ε)
  have h' : HasFDerivAt F (fderiv ℝ F (q ε p)) (q ε (p + (0:ℝ) • v)) := by
    simpa using h.hasFDerivAt
  have he := h'.comp_hasDerivAt (0 : ℝ) hq
  rw [show (v.1, ε * (2 * p.2 * v.2)) = (v.1, (0:ℝ)) + (ε * (2 * p.2 * v.2)) • ((0:E), (1:ℝ)) by ext <;> simp,
    map_add, map_smul, Complex.real_smul] at he
  exact he

private theorem branchD (ε : ℝ) (j : ℂ) (p v : P) {D B : P → ℂ}
    (hD : DifferentiableAt ℝ D (q ε p)) (hB : DifferentiableAt ℝ B (q ε p)) :
    HasDerivAt (fun t : ℝ => branch ε j D B (p + t • v))
      (d D (v.1, 0) (q ε p) + ↑(ε * (2 * p.2 * v.2)) * d D (0, 1) (q ε p) +
        (j * v.2 * B (q ε p) + j * p.2 *
          (d B (v.1, 0) (q ε p) + ↑(ε * (2 * p.2 * v.2)) * d B (0, 1) (q ε p)))) 0 := by
  have ht : HasDerivAt (fun t : ℝ => p.2 + t * v.2) v.2 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const v.2).const_add p.2)
  simpa only [branch, Prod.snd_add, Prod.snd_smul, smul_eq_mul, Pi.mul_apply, zero_smul,
    add_zero, zero_mul] using! (along ε p v hD).add ((ht.ofReal_comp.const_mul j).mul (along ε p v hB))

private def evenNext (D B : P → ℂ) (z : E) (a : ℝ) (p : P) :=
  d D (z, 0) p + (a : ℂ) * (B p + 2 * p.2 * d B (0, 1) p)
private def oddNext (D B : P → ℂ) (z : E) (a : ℝ) (p : P) :=
  d B (z, 0) p + 2 * (a : ℂ) * d D (0, 1) p

private theorem ellD (p : P) (z : E) (a : ℝ) {D B : P → ℂ}
    (hD : DifferentiableAt ℝ D (q 1 p)) (hB : DifferentiableAt ℝ B (q 1 p)) :
    HasDerivAt (fun t : ℝ => branch 1 1 D B (p + t • (z,a)))
      (branch 1 1 (evenNext D B z a) (oddNext D B z a) p) 0 := by
  convert branchD 1 1 p (z,a) hD hB using 1
  simp [branch, evenNext, oddNext, q]
  ring

private theorem splitD (p : P) (z : E) (a : ℝ) {D B : P → ℂ}
    (hD : DifferentiableAt ℝ D (q (-1) p)) (hB : DifferentiableAt ℝ B (q (-1) p)) :
    lineDeriv ℝ (branch (-1) (-Complex.I) D B) p (z,0) + Complex.I * a *
      lineDeriv ℝ (branch (-1) (-Complex.I) D B) p (0,1) =
      branch (-1) (-Complex.I) (evenNext D B z a) (oddNext D B z a) p := by
  rw [lineDeriv, lineDeriv, (branchD (-1) (-Complex.I) p (z,0) hD hB).deriv,
    (branchD (-1) (-Complex.I) p (0,1) hD hB).deriv]
  simp [branch, evenNext, oddNext, q, d, show ((0:E),(0:ℝ)) = (0 : E × ℝ) from rfl]
  ring_nf
  simp [Complex.I_sq]
  ring


/-- Near the origin the two open halves have a common smooth term. The extra
term on the positive half and the split function share two coefficients. -/
def Paired (n : ℕ) (F S : P → ℂ) : Prop :=
  ∃ A D B : P → ℂ, ContDiffAt ℝ n A 0 ∧ ContDiffAt ℝ n D 0 ∧ ContDiffAt ℝ n B 0 ∧
    (∀ᶠ p in 𝓝 (0 : P), 0 < p.2 → F p = A p + branch 1 1 D B p) ∧
    (∀ᶠ p in 𝓝 (0 : P), p.2 < 0 → F p = A p) ∧
    S =ᶠ[𝓝 0] branch (-1) (-Complex.I) D B

omit [NormedSpace ℝ E] in
private theorem qlim (ε : ℝ) : Tendsto (q (E := E) ε) (𝓝 0) (𝓝 0) := by
  have h : Continuous (q (E := E) ε) := by unfold q; fun_prop
  simpa [q] using! h.tendsto 0

private theorem diffNear {F : P → ℂ} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) F 0) :
    ∀ᶠ p in 𝓝 (0 : P), DifferentiableAt ℝ F p := by
  filter_upwards [h.eventually (by simp)] with p hp
  exact hp.differentiableAt (by simp)

theorem Paired.step {n : ℕ} {F S : P → ℂ} (h : Paired (n+1) F S) (z : E) (a : ℝ) :
    Paired n (fun p => lineDeriv ℝ F p (z,a))
      (fun p => lineDeriv ℝ S p (z,0) + Complex.I * a * lineDeriv ℝ S p (0,1)) := by
  obtain ⟨A,D,B,hA,hD,hB,hp,hm,hs⟩ := h
  refine ⟨d A (z,a), evenNext D B z a, oddNext D B z a, hd hA _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hd hD _).add (contDiffAt_const.mul ((hB.of_le (by simp)).add
      ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        contDiffAt_snd)).mul (hd hB _))))
  · exact (hd hB _).add (contDiffAt_const.mul (hd hD _))
  · filter_upwards [eventually_eventually_nhds.mpr hp, diffNear hA,
      (qlim 1).eventually (diffNear hD), (qlim 1).eventually (diffNear hB)] with p hp ha hd' hb ht
    have he : F =ᶠ[𝓝 p] fun y => A y + branch 1 1 D B y := by
      filter_upwards [hp, continuous_snd.continuousAt.eventually (lt_mem_nhds ht)] with y hy hty
      exact hy hty
    rw [he.lineDeriv_eq, lineDeriv]
    have hda : HasDerivAt (fun t : ℝ => A (p + t • (z,a))) (d A (z,a) p) 0 :=
      ha.hasFDerivAt.hasLineDerivAt _
    exact (hda.add (ellD p z a hd' hb)).deriv
  · filter_upwards [eventually_eventually_nhds.mpr hm, diffNear hA] with p hm ha ht
    have he : F =ᶠ[𝓝 p] A := by
      filter_upwards [hm, continuous_snd.continuousAt.eventually (gt_mem_nhds ht)] with y hy hty
      exact hy hty
    rw [he.lineDeriv_eq, ha.lineDeriv_eq_fderiv]
    rfl
  · filter_upwards [eventually_eventually_nhds.mpr hs,
      (qlim (-1)).eventually (diffNear hD), (qlim (-1)).eventually (diffNear hB)] with p hs hd' hb
    have he : S =ᶠ[𝓝 p] branch (-1) (-Complex.I) D B := hs
    rw [he.lineDeriv_eq, he.lineDeriv_eq]
    exact splitD p z a hd' hb

theorem paired_of_profiles {n : ℕ} {F S A D : P → ℂ}
    (hA : ContDiffAt ℝ n A 0) (hD : ContDiffAt ℝ n D 0)
    (hS : ContDiffAt ℝ ∞ S 0)
    (h : ∀ᶠ p in 𝓝 (0 : P), p.2 ≠ 0 →
      F p = A p + (if 0 < p.2 then D (p.1, p.2 ^ 2) else 0) ∧
      S p = D (p.1, -(p.2 ^ 2))) : Paired n F S := by
  refine ⟨A,D,fun _ => 0,hA,hD,contDiffAt_const,?_,?_,?_⟩
  · filter_upwards [h] with p hp ht
    simpa [branch, q, ht] using (hp ht.ne').1
  · filter_upwards [h] with p hp ht
    simpa [ht.not_gt] using (hp ht.ne).1
  · filter_upwards [h.eventually_nhds, (hS.of_le (m := 1) (by simp)).eventually (by simp),
      (qlim (-1)).eventually (hD.eventually (by simp))] with p hp hs hd'
    have he (y : P) (hy : y.2 ≠ 0 → F y = A y + (if 0 < y.2 then D (y.1, y.2 ^ 2) else 0) ∧
        S y = D (y.1, -(y.2 ^ 2))) (ht : y.2 ≠ 0) : S y = D (q (-1) y) := by
      simpa [q] using (hy ht).2
    simp only [branch, mul_zero, add_zero]
    by_cases ht : p.2 = 0
    · have hlim : Tendsto (fun t : ℝ => (p.1,t)) (𝓝[>] 0) (𝓝 p) := by
        have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 p.2) := by
          rw [ht]
          exact tendsto_id.mono_left nhdsWithin_le_nhds
        exact tendsto_const_nhds.prodMk_nhds hi
      have hq : Continuous (q (E := E) (-1)) := by unfold q; fun_prop
      apply tendsto_nhds_unique (hs.continuousAt.tendsto.comp hlim)
      apply ((hd'.continuousAt.tendsto.comp (hq.tendsto p)).comp hlim).congr'
      filter_upwards [hlim.eventually hp, self_mem_nhdsWithin] with t hy ht'
      exact (he (p.1,t) hy (ne_of_gt (show 0 < t from ht'))).symm
    · exact he _ hp.self_of_nhds ht

theorem Paired.limits {F S : P → ℂ} (h : Paired 0 F S) :
    ∃ L M : ℂ, Tendsto (fun t => F (0,t)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun t => F (0,t)) (𝓝[<] 0) (𝓝 M) ∧ L - M = S 0 := by
  obtain ⟨A,D,B,hA,hD,hB,hp,hm,hs⟩ := h
  have hlim : Tendsto (fun t : ℝ => ((0:E),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hb : Tendsto (branch 1 1 D B) (𝓝 (0 : P)) (𝓝 (D 0)) := by
    have ht : Tendsto (fun p : P => (p.2 : ℂ)) (𝓝 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto
    simpa only [mul_zero, zero_mul, add_zero] using!
      (hD.continuousAt.tendsto.comp (qlim 1)).add
        (((tendsto_const_nhds (x := (1:ℂ))).mul ht).mul (hB.continuousAt.tendsto.comp (qlim 1)))
  refine ⟨A 0 + D 0, A 0, ?_, ?_, ?_⟩
  · apply (((hA.continuousAt.tendsto.add hb).comp hlim).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(hlim.eventually hp).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    exact (ht ht').symm
  · apply ((hA.continuousAt.tendsto.comp hlim).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(hlim.eventually hm).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    exact (ht ht').symm
  · rw [hs.self_of_nhds]
    simp [branch, q, show ((0:E),(0:ℝ)) = (0 : E × ℝ) from rfl]

end Langlands.RealReductive.Jump
