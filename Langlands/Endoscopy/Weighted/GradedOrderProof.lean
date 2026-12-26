import Langlands.Endoscopy.Weighted.GradedOrder
import Langlands.Endoscopy.Weighted.FilteredPoleProof
import Langlands.Endoscopy.Weighted.GradedLawProof
import Langlands.Endoscopy.Weighted.UnipotentBijectionProof
import Langlands.LocalField.FiniteSubextensionsBoundedDegreeProof

/-! # Proof of the change of extremal weight in the order of a single wall

`gradedOrder` proves `RankOne.GradedOrderStatement`. It applies
`gradedOrder_of_gradedLaw_filteredPole`, which derives the statement from
`RankOne.GradedLawStatement` and `RankOne.FilteredPoleStatement`, to their proofs
`gradedLaw` and `filteredPole`.

* `surjective_of_filtration`: a map triangular along a finite filtration, with an invertible
  linear part preserving the filtration, is surjective
  (from `UnipotentBijection.surjective_of_triangular`).
* `exists_eval_ne_zero_of_small`: a nonzero polynomial has no roots in a punctured ball
  around zero.
* `eventually_norm_eq`: over an ultrametric field, a pole identity of order `l` gives
  `‖g x‖ = C * ‖t‖ ^ (-l)` on the fibre of the displacement over a point where the leading
  coefficient vector is nonzero, for all small nonzero `t`.
* `orderComparison`: comparison of two orders over a field with discrete norm group, by
  comparing logarithms of norms at `t` and `ϖ * t`.
-/

noncomputable section

open Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe t

namespace GradedOrder

section Algebra

variable {F : Type*} [Field F] {n : ℕ}

/-- The determinant of `1 - A(t)` is the evaluation of the determinant of `1 - A`. -/
theorem det_one_sub_eval (A : Matrix (Fin n) (Fin n) (Polynomial F)) (s : F) :
    (1 - A.map (Polynomial.eval s)).det = ((1 - A).det).eval s := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]

/-- A map triangular along a finite filtration whose linear part is an invertible matrix
preserving the filtration is surjective. -/
theorem surjective_of_filtration {m : ℕ} (W : ℕ → Submodule F (Fin n → F)) (h0 : W 0 = ⊤)
    (hm : W m = ⊥) (B : Matrix (Fin n) (Fin n) F) (hB : B.det ≠ 0)
    (hBW : ∀ i, ∀ s ∈ W i, B.mulVec s ∈ W i) (Φ : (Fin n → F) → Fin n → F)
    (hΦ : ∀ i x, ∀ s ∈ W i, Φ (x + s) - Φ x - B.mulVec s ∈ W (i + 1)) :
    Function.Surjective Φ := by
  have hU : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hinj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr hU)
  have hinv : ∀ i, ∀ s ∈ W i, B⁻¹.mulVec s ∈ W i := by
    intro i s hs
    let R : W i →ₗ[F] W i := (Matrix.mulVecLin B).restrict (hBW i)
    have hRinj : Function.Injective R := by
      intro a b hab
      apply Subtype.ext
      exact hinj (congrArg Subtype.val hab)
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hRinj) ⟨s, hs⟩
    have hy' : B.mulVec y = s := congrArg Subtype.val hy
    rw [← hy', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
    exact y.2
  let Ψ : (Fin n → F) → Fin n → F := fun x => B⁻¹.mulVec (Φ x)
  have hΨ : ∀ i x, ∀ s ∈ W i, Ψ (x + s) - Ψ x - s ∈ W (i + 1) := by
    intro i x s hs
    have h := hinv (i + 1) _ (hΦ i x s hs)
    have e : B⁻¹.mulVec (Φ (x + s) - Φ x - B.mulVec s) = Ψ (x + s) - Ψ x - s := by
      simp only [Ψ, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU,
        Matrix.one_mulVec]
    rwa [e] at h
  have hsurj := UnipotentBijection.surjective_of_triangular W m h0 hm Ψ hΨ
  intro z
  obtain ⟨x, hx⟩ := hsurj (B⁻¹.mulVec z)
  refine ⟨x, ?_⟩
  have h := congrArg B.mulVec hx
  simp only [Ψ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec] at h
  exact h

/-- A nonzero multivariate polynomial over an infinite field has a nonzero value. -/
theorem exists_eval_ne_zero [Infinite F] {σ : Type*} {p : MvPolynomial σ F} (hp : p ≠ 0) :
    ∃ z : σ → F, MvPolynomial.eval z p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun z => by simpa using h z)

end Algebra

section Analysis

variable {K : Type*} [NontriviallyNormedField K]

/-- A nonzero polynomial does not vanish at small nonzero arguments. -/
theorem exists_eval_ne_zero_of_small (p : Polynomial K) (hp : p ≠ 0) :
    ∃ ε > 0, ∀ s : K, s ≠ 0 → ‖s‖ < ε → p.eval s ≠ 0 := by
  have hS : ({x | p.IsRoot x} \ {0} : Set K).Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).sdiff
  have h0 : (0 : K) ∉ ({x | p.IsRoot x} \ {0} : Set K) := fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨ε, hε, fun s hs hsε hroot => ?_⟩
  have hmem : s ∈ ({x | p.IsRoot x} \ {0} : Set K)ᶜ :=
    hball (by rwa [Metric.mem_ball, dist_zero_right])
  exact hmem ⟨hroot, hs⟩

/-- Some small nonzero parameter `s` satisfies an eventual property together with `ϖ * s`. -/
theorem exists_pair (ϖ : K) (hϖ : ϖ ≠ 0) {E : K → Prop} (hE : ∀ᶠ s in 𝓝[≠] (0 : K), E s) :
    ∃ s : K, s ≠ 0 ∧ E s ∧ E (ϖ * s) := by
  have hT : Tendsto (fun s => ϖ * s) (𝓝[≠] (0 : K)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (fun s => ϖ * s) (𝓝 (0 : K)) (𝓝 (ϖ * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_ne_zero hϖ hs
  obtain ⟨s, hs0, h1, h2⟩ := ((eventually_mem_nhdsWithin).and (hE.and (hT.eventually hE))).exists
  exact ⟨s, hs0, h1, h2⟩

variable [IsUltrametricDist K]

/-- Over an ultrametric field, the norm of a vector function with a pole of order `l` on the
fibre of the displacement over `z` is `C * ‖s‖ ^ (-l)` for all small nonzero `s`, where `C` is
the norm of the leading coefficient vector at `z` divided by the norm of the unit at zero. -/
theorem eventually_norm_eq {n : ℕ} {ι : Type} [Fintype ι] (Δ : K → (Fin n → K) → Fin n → K)
    (g : (Fin n → K) → ι → K) (l : ℕ) (u : Polynomial K)
    (Q : ι → Polynomial (MvPolynomial (Fin n) K)) (hu : u.eval 0 ≠ 0)
    (hQ : ∀ s x j, (Q j).eval₂ (MvPolynomial.eval (Δ s x)) s = s ^ l * u.eval s * g x j)
    (z : Fin n → K) (hz : (fun j => MvPolynomial.eval z ((Q j).coeff 0)) ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : K), ∀ x, Δ s x = z →
      ‖g x‖ = ‖fun j => MvPolynomial.eval z ((Q j).coeff 0)‖ / ‖u.eval 0‖ * ‖s‖ ^ (-(l : ℝ)) := by
  set c : ι → K := fun j => MvPolynomial.eval z ((Q j).coeff 0) with hc_def
  let q : K → ι → K := fun s j => ((Q j).map (MvPolynomial.eval z)).eval s
  have hq_cont : Continuous q := continuous_pi fun j => Polynomial.continuous _
  have hq0 : q 0 = c := by
    funext j
    simp only [q, c, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hz
  have hupos : 0 < ‖u.eval 0‖ := norm_pos_iff.mpr hu
  have h1 : ∀ᶠ s in 𝓝 (0 : K), ‖q s - c‖ < ‖c‖ := by
    have h := hq_cont.tendsto 0
    rw [hq0] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds c hcpos)] with s hs
    rwa [dist_eq_norm] at hs
  have h2 : ∀ᶠ s in 𝓝 (0 : K), ‖u.eval s - u.eval 0‖ < ‖u.eval 0‖ := by
    have h := (Polynomial.continuous u).tendsto 0
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ hupos)] with s hs
    rwa [dist_eq_norm] at hs
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with s hs1 hs2 hs0 x hx
  have hs0' : s ≠ 0 := hs0
  have hqn : ‖q s‖ = ‖c‖ := by
    have e : q s = c + (q s - c) := by abel
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hs1)]
    exact max_eq_left hs1.le
  have hun : ‖u.eval s‖ = ‖u.eval 0‖ := by
    have e : u.eval s = u.eval 0 + (u.eval s - u.eval 0) := by abel
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hs2)]
    exact max_eq_left hs2.le
  have hqs : q s = (s ^ l * u.eval s) • g x := by
    funext j
    simp only [q, Pi.smul_apply, smul_eq_mul, Polynomial.eval_map]
    rw [← hx]
    exact hQ s x j
  rw [hqs, norm_smul, norm_mul, norm_pow, hun] at hqn
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs0'
  rw [Real.rpow_neg hspos.le, Real.rpow_natCast, ← hqn]
  have hpow : 0 < ‖s‖ ^ l := pow_pos hspos l
  field_simp

/-- The logarithm of `C * σ ^ (-l)`. -/
theorem log_mul_rpow_neg {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (l : ℝ) :
    Real.log (C * σ ^ (-l)) = Real.log C - l * Real.log σ := by
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hσ _).ne', Real.log_rpow hσ]
  ring

/-- **Comparison of orders.** Over an ultrametric field whose nonzero norms are the integer
powers of `‖ϖ‖`, with `0 < ‖ϖ‖ < 1`, let `Δ s` be surjective for all small nonzero `s` and let
`v` have a pole of order `k` for `Δ`. For `r ≥ 0` the order `k * r` is natural when every
`‖v x‖ ^ r` is a norm, and every vector function of norm `‖v x‖ ^ r` with a pole of order `l`
for `Δ` has `l = k * r`. -/
theorem orderComparison (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    (hdisc : ∀ a : K, a ≠ 0 → ∃ m : ℤ, ‖a‖ = ‖ϖ‖ ^ m)
    {n : ℕ} (Δ : K → (Fin n → K) → Fin n → K)
    (hsurj : ∃ ε > 0, ∀ s : K, s ≠ 0 → ‖s‖ < ε → Function.Surjective (Δ s))
    {κ : Type} [Fintype κ] (v : (Fin n → K) → κ → K) (k : ℕ) (hk : Pole Δ v k)
    (r : ℝ) (hr : 0 ≤ r) :
    ((∀ x, ∃ w : K, ‖v x‖ ^ r = ‖w‖) → ∃ d : ℕ, (d : ℝ) = k * r) ∧
    ∀ {ι : Type} [Fintype ι] (g : (Fin n → K) → ι → K) (l : ℕ),
      Pole Δ g l → (∀ x, ‖g x‖ = ‖v x‖ ^ r) → (l : ℝ) = k * r := by
  have hϖ : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  have hL : Real.log ‖ϖ‖ < 0 := Real.log_neg hϖ0 hϖ1
  have hS : ∀ᶠ s in 𝓝[≠] (0 : K), Function.Surjective (Δ s) := by
    obtain ⟨ε, hε, h⟩ := hsurj
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    exact ⟨ε, hε, fun s hs hs0 => h s hs0 (by rwa [dist_zero_right] at hs)⟩
  obtain ⟨u, P, hu, ⟨-, -, j0, hj0⟩, hP⟩ := hk
  rw [Nat.sub_self] at hj0
  -- the leading coefficient vector of `P` at `z`
  let cP : (Fin n → K) → κ → K := fun z j => MvPolynomial.eval z ((P j).coeff 0)
  have hupos : 0 < ‖u.eval 0‖ := norm_pos_iff.mpr hu
  -- logarithm of `‖v x‖` on the fibre over `z`
  have hvlog : ∀ z, cP z ≠ 0 → ∀ᶠ s in 𝓝[≠] (0 : K), ∀ x, Δ s x = z →
      0 < ‖v x‖ ∧ Real.log ‖v x‖ =
        Real.log (‖cP z‖ / ‖u.eval 0‖) - k * Real.log ‖s‖ := by
    intro z hz
    have hC : 0 < ‖cP z‖ / ‖u.eval 0‖ := div_pos (norm_pos_iff.mpr hz) hupos
    filter_upwards [eventually_norm_eq Δ v k u P hu hP z hz, self_mem_nhdsWithin]
      with s hs hs0 x hx
    have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    rw [hs x hx]
    exact ⟨mul_pos hC (Real.rpow_pos_of_pos hspos _), log_mul_rpow_neg hC hspos _⟩
  have hlogϖ : ∀ s : K, s ≠ 0 → Real.log ‖ϖ * s‖ = Real.log ‖ϖ‖ + Real.log ‖s‖ := by
    intro s hs
    rw [norm_mul, Real.log_mul hϖ0.ne' (norm_pos_iff.mpr hs).ne']
  refine ⟨fun hw => ?_, fun {ι} _ g l hg hgv => ?_⟩
  · -- integrality of `k * r`
    obtain ⟨z, hz⟩ := exists_eval_ne_zero hj0
    have hcz : cP z ≠ 0 := fun h => hz (congrFun h j0)
    obtain ⟨s, hs0, ⟨hs1, hs2⟩, ⟨hs1', hs2'⟩⟩ := exists_pair ϖ hϖ (hS.and (hvlog z hcz))
    obtain ⟨x1, hx1⟩ := hs1 z
    obtain ⟨x2, hx2⟩ := hs1' z
    obtain ⟨hv1, e1⟩ := hs2 x1 hx1
    obtain ⟨hv2, e2⟩ := hs2' x2 hx2
    obtain ⟨w1, hw1⟩ := hw x1
    obtain ⟨w2, hw2⟩ := hw x2
    have hw1pos : 0 < ‖w1‖ := hw1 ▸ Real.rpow_pos_of_pos hv1 r
    have hw2pos : 0 < ‖w2‖ := hw2 ▸ Real.rpow_pos_of_pos hv2 r
    have hw1' : w1 ≠ 0 := norm_pos_iff.mp hw1pos
    have hw2' : w2 ≠ 0 := norm_pos_iff.mp hw2pos
    obtain ⟨m, hm⟩ := hdisc (w2 / w1) (div_ne_zero hw2' hw1')
    have em : Real.log ‖w2‖ - Real.log ‖w1‖ = m * Real.log ‖ϖ‖ := by
      rw [← Real.log_div hw2pos.ne' hw1pos.ne', ← norm_div, hm, Real.log_zpow]
    rw [← hw1, Real.log_rpow hv1, e1] at em
    rw [← hw2, Real.log_rpow hv2, e2, hlogϖ s hs0] at em
    have hkey : ((m : ℝ) + k * r) * Real.log ‖ϖ‖ = 0 := by linear_combination -em
    have hmk : (k : ℝ) * r = -m := by
      rcases mul_eq_zero.mp hkey with h | h
      · linarith
      · exact absurd h hL.ne
    have hnn : (0 : ℤ) ≤ -m := by
      have : (0 : ℝ) ≤ -m := hmk ▸ mul_nonneg (Nat.cast_nonneg k) hr
      exact_mod_cast this
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hnn
    refine ⟨d, ?_⟩
    rw [hmk]
    have : ((d : ℤ) : ℝ) = ((-m : ℤ) : ℝ) := by rw [hd]
    push_cast at this
    exact this
  · -- comparison with another vector function
    obtain ⟨u', Q, hu', ⟨-, -, i0, hi0⟩, hQ⟩ := hg
    rw [Nat.sub_self] at hi0
    let cQ : (Fin n → K) → ι → K := fun z i => MvPolynomial.eval z ((Q i).coeff 0)
    obtain ⟨z, hz⟩ := exists_eval_ne_zero (mul_ne_zero hj0 hi0)
    rw [map_mul] at hz
    have hcPz : cP z ≠ 0 := fun h => hz (by rw [show MvPolynomial.eval z ((P j0).coeff 0) = 0
      from congrFun h j0, zero_mul])
    have hcQz : cQ z ≠ 0 := fun h => hz (by rw [show MvPolynomial.eval z ((Q i0).coeff 0) = 0
      from congrFun h i0, mul_zero])
    have hu'pos : 0 < ‖u'.eval 0‖ := norm_pos_iff.mpr hu'
    have hC' : 0 < ‖cQ z‖ / ‖u'.eval 0‖ := div_pos (norm_pos_iff.mpr hcQz) hu'pos
    have hglog : ∀ᶠ s in 𝓝[≠] (0 : K), ∀ x, Δ s x = z →
        Real.log ‖g x‖ = Real.log (‖cQ z‖ / ‖u'.eval 0‖) - l * Real.log ‖s‖ := by
      filter_upwards [eventually_norm_eq Δ g l u' Q hu' hQ z hcQz, self_mem_nhdsWithin]
        with s hs hs0 x hx
      rw [hs x hx]
      exact log_mul_rpow_neg hC' (norm_pos_iff.mpr hs0) _
    obtain ⟨s, hs0, ⟨hs1, hs2, hs3⟩, ⟨hs1', hs2', hs3'⟩⟩ :=
      exists_pair ϖ hϖ (hS.and ((hvlog z hcPz).and hglog))
    obtain ⟨x1, hx1⟩ := hs1 z
    obtain ⟨x2, hx2⟩ := hs1' z
    obtain ⟨hv1, e1⟩ := hs2 x1 hx1
    obtain ⟨hv2, e2⟩ := hs2' x2 hx2
    have f1 := hs3 x1 hx1
    have f2 := hs3' x2 hx2
    rw [hgv, Real.log_rpow hv1, e1] at f1
    rw [hgv, Real.log_rpow hv2, e2, hlogϖ s hs0] at f2
    have hkey : ((l : ℝ) - k * r) * Real.log ‖ϖ‖ = 0 := by linear_combination f2 - f1
    rcases mul_eq_zero.mp hkey with h | h
    · linarith
    · exact absurd h hL.ne

end Analysis

end GradedOrder

open GradedOrder

/-- **Change of extremal weight in the order of a single wall**, from the filtration of a
graded law and the existence and uniqueness of the pole order on a filtered radical. -/
theorem gradedOrder_of_gradedLaw_filteredPole (hL : GradedLawStatement.{t})
    (hP : FilteredPoleStatement.{t}) : GradedOrderStatement.{t} := by
  intro F _ _ _ _ n D κ _ f hf0 v
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  obtain ⟨-, ⟨t0, ht0⟩, m, W, h0, hm, hanti, -, hB⟩ := hL D
  -- the pole order exists
  obtain ⟨k, hk, -⟩ := hP F n m D.p D.A ⟨t0, ht0⟩
    (fun s _ => ⟨W, h0, hm, hanti, (hB s).1, (hB s).2⟩) κ f hf0
  have hpole : Pole D.Δ v (D.poleOrder f) := Nat.sInf_mem (s := {k | Pole D.Δ v k}) ⟨k, hk⟩
  refine ⟨hpole, fun r hr => ?_⟩
  -- surjectivity of the displacement at small nonzero parameters
  have hdet : (1 - D.A).det ≠ 0 := by
    intro h
    apply ht0
    rw [det_one_sub_eval, h, Polynomial.eval_zero]
  obtain ⟨ε, hε, hsmall⟩ := exists_eval_ne_zero_of_small _ hdet
  have hsurj : ∃ ε > 0, ∀ s : F, s ≠ 0 → ‖s‖ < ε → Function.Surjective (D.Δ s) := by
    refine ⟨ε, hε, fun s hs hsε => ?_⟩
    have hBs : (1 - D.A.map (Polynomial.eval s)).det ≠ 0 := by
      rw [det_one_sub_eval]
      exact hsmall s hs hsε
    exact surjective_of_filtration W h0 hm _ hBs (hB s).1 (D.Δ s) (hB s).2
  have hc := orderComparison (LocalField.uniformizer F)
    (LocalField.FiniteSubextensionsBoundedDegree.baseNorm_pos F)
    (LocalField.FiniteSubextensionsBoundedDegree.baseNorm_lt_one F)
    (LocalField.FiniteSubextensionsBoundedDegree.baseNorm_eq_zpow F)
    D.Δ hsurj v (D.poleOrder f) hpole r hr
  exact fun hw => ⟨hc.1 hw, fun g l hg hgv => hc.2 g l hg hgv⟩

/-- **Change of extremal weight in the order of a single wall** (Arthur, *The local behaviour
of weighted orbital integrals*, §3, (3.4)–(3.5)). -/
theorem gradedOrder : GradedOrderStatement.{t} :=
  gradedOrder_of_gradedLaw_filteredPole gradedLaw filteredPole

end Langlands.Endoscopy.Weighted.Unramified.RankOne
