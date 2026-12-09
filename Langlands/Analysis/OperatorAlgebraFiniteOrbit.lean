import Langlands.MathlibBase
import Langlands.Algebra.StandardPolynomial

/-!
# Star algebras of operators with simple modules of bounded dimension

Let `H` be a nonzero complex Hilbert space, `𝔅` a star subalgebra of `H →L[ℂ] H` and `S` a set
of operators commuting with `𝔅` such that the only closed subspaces invariant under `𝔅` and `S`
are `⊥` and `⊤`. If every simple left `𝔅`-module `𝔅 ⧸ 𝔪` (`𝔪` a maximal left ideal) has
dimension at most `N`, then `𝔅` has a nonzero finite-dimensional invariant subspace
(`exists_finiteDimensional_invariant`).

The proof works in the norm closure `A` of `𝔅`:

* `𝔅` has zero Jacobson radical (`eq_zero_of_mem_maximal`), so it satisfies the standard
  identity `s_n` for `n > N²`, and so does `A` by continuity;
* `A` is prime (`closure_prime`);
* in a prime C*-algebra satisfying `s_{2k+1}` there are no `k + 1` nonzero mutually orthogonal
  self-adjoint elements (`false_of_orthogonal`, from the staircase lemma
  `Langlands.Algebra.false_of_staircase`); hence every self-adjoint element of `A` has finite
  spectrum (`spectrum_finite`), `A` has a projection `p ≠ 0` with `p A p = ℂ p`
  (`exists_minimal_projection`, `corner_eq_smul`), and for `ξ = p ξ` nonzero the orbit `𝔅 ξ`
  has dimension at most `k`.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Langlands.Algebra

namespace Langlands.OperatorAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In `H →L[ℂ] H`, `x F F = 0` implies `x F = 0` for self-adjoint `F`. -/
theorem mul_eq_zero_of_mul_mul_self_eq_zero {x F : H →L[ℂ] H} (hF : IsSelfAdjoint F)
    (h : x * F * F = 0) : x * F = 0 := by
  have : (x * F) * star (x * F) = 0 := by
    rw [star_mul, hF.star_eq, ← mul_assoc, h, zero_mul]
  exact mul_star_self_eq_zero.mp this

/-- The standard polynomial is a continuous function of its arguments. -/
theorem continuous_standardPolynomial {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) :
    Continuous fun x : Fin n → R => standardPolynomial x := by
  unfold standardPolynomial
  refine continuous_finsetSum _ fun σ _ => ?_
  simp only [zsmul_eq_mul, List.ofFn_eq_map]
  exact continuous_const.mul (continuous_list_prod _ fun i _ => continuous_apply _)

/-- **Zero Jacobson radical.** An element of a star subalgebra `𝔅` of `H →L[ℂ] H` lying in every
maximal left ideal of `𝔅` is zero. -/
theorem eq_zero_of_mem_maximal (𝔅 : StarSubalgebra ℂ (H →L[ℂ] H)) (y : 𝔅)
    (hy : ∀ 𝔪 : Ideal 𝔅, 𝔪.IsMaximal → y ∈ 𝔪) : y = 0 := by
  set z : 𝔅 := star y * y with hz
  have hzm : ∀ 𝔪 : Ideal 𝔅, 𝔪.IsMaximal → z ∈ 𝔪 := fun 𝔪 h𝔪 =>
    𝔪.smul_mem (star y) (hy 𝔪 h𝔪)
  have hsa : IsSelfAdjoint (z : H →L[ℂ] H) := by
    have : IsSelfAdjoint z := IsSelfAdjoint.star_mul_self y
    exact this.map 𝔅.subtype
  have hspec : ∀ μ ∈ spectrum ℂ (z : H →L[ℂ] H), μ = 0 := by
    intro μ hμ
    by_contra hμ0
    have hre := hsa.mem_spectrum_eq_re hμ
    set r : ℝ := μ.re
    have hr0 : r ≠ 0 := by
      intro h
      apply hμ0
      rw [hre, h, Complex.ofReal_zero]
    set u : 𝔅 := 1 - ((r⁻¹ : ℝ) : ℂ) • z with hu
    have hleft : ∃ w : 𝔅, w * u = 1 := by
      by_contra hno
      push Not at hno
      have hne : Ideal.span ({u} : Set 𝔅) ≠ ⊤ := by
        intro htop
        have h1 : (1 : 𝔅) ∈ Ideal.span ({u} : Set 𝔅) := htop ▸ Submodule.mem_top
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h1
        exact hno w hw
      obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
      have hum : u ∈ 𝔪 := hle (Ideal.subset_span rfl)
      have h1 : (1 : 𝔅) ∈ 𝔪 := by
        have : (1 : 𝔅) = u + ((r⁻¹ : ℝ) : ℂ) • z := by rw [hu, sub_add_cancel]
        rw [this]
        exact 𝔪.add_mem hum (𝔪.smul_of_tower_mem _ (hzm 𝔪 h𝔪))
      exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    obtain ⟨w, hw⟩ := hleft
    have hu_sa : star (u : H →L[ℂ] H) = u := by
      rw [hu, AddSubgroupClass.coe_sub, SetLike.val_smul, OneMemClass.coe_one, star_sub,
        star_one, star_smul, hsa.star_eq, Complex.star_def, Complex.conj_ofReal]
    have hw' : (w : H →L[ℂ] H) * u = 1 := by
      rw [← MulMemClass.coe_mul, hw, OneMemClass.coe_one]
    have hw'' : (u : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := by
      have := congrArg star hw'
      rwa [star_mul, hu_sa, star_one] at this
    have hww : star (w : H →L[ℂ] H) = w := by
      calc star (w : H →L[ℂ] H) = ((w : H →L[ℂ] H) * u) * star (w : H →L[ℂ] H) := by
            rw [hw', one_mul]
        _ = w * (u * star (w : H →L[ℂ] H)) := mul_assoc _ _ _
        _ = w := by rw [hw'', mul_one]
    have hunit : IsUnit (u : H →L[ℂ] H) :=
      ⟨⟨u, w, by rw [← hww]; exact hw'', hw'⟩, rfl⟩
    apply spectrum.mem_iff.mp hμ
    have heq : algebraMap ℂ (H →L[ℂ] H) μ - z = algebraMap ℂ (H →L[ℂ] H) μ * u := by
      rw [hu, AddSubgroupClass.coe_sub, SetLike.val_smul, OneMemClass.coe_one, mul_sub,
        mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, hre,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hr0, Complex.ofReal_one, one_smul]
    rw [heq]
    refine IsUnit.mul ?_ hunit
    exact (isUnit_iff_ne_zero.mpr hμ0).map _
  have hrad : spectralRadius ℂ (z : H →L[ℂ] H) = 0 := by
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun μ hμ => ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hμ
    rcases hμ with hμ | hμ
    · rw [hspec μ hμ, nnnorm_zero, ENNReal.coe_zero]
    · rw [Set.mem_singleton_iff.mp hμ, nnnorm_zero, ENNReal.coe_zero]
  rw [hsa.spectralRadius_eq_nnnorm, ENNReal.coe_eq_zero, nnnorm_eq_zero] at hrad
  have hz0 : z = 0 := Subtype.ext hrad
  rw [hz] at hz0
  exact star_mul_self_eq_zero.mp hz0

/-- If every simple left module `𝔅 ⧸ 𝔪` of a star subalgebra `𝔅` of `H →L[ℂ] H` has dimension at
most `N`, the norm closure of `𝔅` satisfies the standard identity `s_n` for every `n > N²`. -/
theorem standardPolynomial_closure_eq_zero (𝔅 : StarSubalgebra ℂ (H →L[ℂ] H)) (N : ℕ)
    (hN : ∀ 𝔪 : Ideal 𝔅, 𝔪.IsMaximal → Module.rank ℂ (𝔅 ⧸ 𝔪) ≤ N) {n : ℕ} (hn : N * N < n)
    (x : Fin n → H →L[ℂ] H) (hx : ∀ i, x i ∈ 𝔅.topologicalClosure) :
    standardPolynomial x = 0 := by
  have hB : ∀ y : Fin n → 𝔅, standardPolynomial y = 0 := fun y =>
    eq_zero_of_mem_maximal 𝔅 _ fun 𝔪 h𝔪 =>
      standardPolynomial_mem_of_rank_le (k := ℂ) 𝔪 N (hN 𝔪 h𝔪) hn y
  have hsub : Set.pi Set.univ (fun _ : Fin n => (𝔅 : Set (H →L[ℂ] H))) ⊆
      {x | standardPolynomial x = 0} := by
    intro x hx
    have := map_standardPolynomial (SubringClass.subtype 𝔅) (fun i => ⟨x i, hx i trivial⟩)
    rw [hB, map_zero] at this
    exact this.symm
  have hcl : IsClosed {x : Fin n → H →L[ℂ] H | standardPolynomial x = 0} :=
    isClosed_eq (continuous_standardPolynomial n) continuous_const
  have hmem : x ∈ closure (Set.pi Set.univ (fun _ : Fin n => (𝔅 : Set (H →L[ℂ] H)))) := by
    rw [closure_pi_set]
    intro i _
    have := hx i
    rwa [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at this
  exact closure_minimal hsub hcl hmem

/-- **Primeness of the closure.** If the only closed subspaces invariant under `𝔅` and under a
set `S` of operators commuting with `𝔅` are `⊥` and `⊤`, then the norm closure `A` of `𝔅` is a
prime algebra: `a A b ≠ 0` for nonzero `a, b ∈ A`. -/
theorem closure_prime (𝔅 : StarSubalgebra ℂ (H →L[ℂ] H)) (S : Set (H →L[ℂ] H))
    (hS : ∀ s ∈ S, ∀ b ∈ 𝔅, s * b = b * s)
    (hirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ b ∈ 𝔅, ∀ x ∈ Q, b x ∈ Q) →
      (∀ s ∈ S, ∀ x ∈ Q, s x ∈ Q) → Q = ⊥ ∨ Q = ⊤) :
    ∀ a ∈ 𝔅.topologicalClosure, ∀ b ∈ 𝔅.topologicalClosure, a ≠ 0 → b ≠ 0 →
      ∃ m ∈ 𝔅.topologicalClosure, a * m * b ≠ 0 := by
  intro a ha b hb ha0 hb0
  by_contra hcon
  push Not at hcon
  set A := 𝔅.topologicalClosure with hA
  have hSA : ∀ s ∈ S, ∀ m ∈ A, s * m = m * s := by
    intro s hs m hm
    have hcl : IsClosed {m : H →L[ℂ] H | s * m = m * s} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    have hsub : (𝔅 : Set (H →L[ℂ] H)) ⊆ {m | s * m = m * s} := fun m hm => hS s hs m hm
    have hm' : m ∈ closure (𝔅 : Set (H →L[ℂ] H)) := by
      rwa [← StarSubalgebra.topologicalClosure_coe]
    exact closure_minimal hsub hcl hm'
  let gen : Set H := {v | ∃ m ∈ A, ∃ x, v = (m * b) x}
  let Q := (Submodule.span ℂ gen).topologicalClosure
  have hQcl : IsClosed (Q : Set H) := Submodule.isClosed_topologicalClosure _
  have hinv : ∀ T : H →L[ℂ] H, (∀ v ∈ gen, T v ∈ gen) → ∀ x ∈ Q, T x ∈ Q := by
    intro T hT x hx
    have hspan : Set.MapsTo T (Submodule.span ℂ gen) (Submodule.span ℂ gen) := by
      have : Submodule.span ℂ gen ≤ (Submodule.span ℂ gen).comap (T : H →ₗ[ℂ] H) :=
        Submodule.span_le.mpr fun v hv => Submodule.subset_span (hT v hv)
      exact fun y hy => this hy
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
    exact map_mem_closure T.continuous hx hspan
  have hQB : ∀ c ∈ 𝔅, ∀ x ∈ Q, c x ∈ Q := fun c hc => hinv c (by
    rintro v ⟨m, hm, x, rfl⟩
    exact ⟨c * m, A.mul_mem (𝔅.le_topologicalClosure hc) hm, x, by
      rw [mul_assoc]; rfl⟩)
  have hQS : ∀ s ∈ S, ∀ x ∈ Q, s x ∈ Q := fun s hs => hinv s (by
    rintro v ⟨m, hm, x, rfl⟩
    refine ⟨m, hm, s x, ?_⟩
    have h1 := hSA s hs m hm
    have h2 := hSA s hs b hb
    calc s ((m * b) x) = (s * (m * b)) x := rfl
      _ = ((m * b) * s) x := by rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
      _ = (m * b) (s x) := rfl)
  rcases hirr Q hQcl hQB hQS with hQ | hQ
  · apply hb0
    ext x
    have : b x ∈ Q := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨1, A.one_mem, x, by rw [one_mul]⟩)
    rw [hQ] at this
    simpa using this
  · apply ha0
    ext x
    have hx : x ∈ Q := hQ ▸ Submodule.mem_top
    have hker : Q ≤ LinearMap.ker (a : H →ₗ[ℂ] H) := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro v ⟨m, hm, y, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        have := hcon m hm
        calc a ((m * b) y) = (a * m * b) y := by rw [mul_assoc]; rfl
          _ = 0 := by rw [this]; rfl
      · exact a.isClosed_ker
    simpa using hker hx

section Prime

variable (A : StarSubalgebra ℂ (H →L[ℂ] H))

/-- In a prime star subalgebra of `H →L[ℂ] H` satisfying the standard identity `s_{2k+1}`
there are no `k + 1` nonzero, mutually orthogonal, self-adjoint elements. -/
theorem false_of_orthogonal
    (hprime : ∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ 0 → ∃ m ∈ A, a * m * b ≠ 0) (k : ℕ)
    (hPI : ∀ x : Fin (2 * k + 1) → H →L[ℂ] H, (∀ i, x i ∈ A) → standardPolynomial x = 0)
    (F : ℕ → H →L[ℂ] H) (hFA : ∀ i ≤ k, F i ∈ A) (hFne : ∀ i ≤ k, F i ≠ 0)
    (horth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → F i * F j = 0)
    (hsa : ∀ i ≤ k, IsSelfAdjoint (F i)) : False :=
  false_of_staircase A.toSubalgebra.toSubring hprime k hPI F hFA hFne horth
    fun i hi _ hx => mul_eq_zero_of_mul_mul_self_eq_zero (hsa i hi) hx

variable [hA : IsClosed (A : Set (H →L[ℂ] H))]

/-- In a closed, prime star subalgebra of `H →L[ℂ] H` satisfying a standard identity
`s_{2k+1}`, every self-adjoint element has finite spectrum. -/
theorem spectrum_finite [Nontrivial H]
    (hprime : ∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ 0 → ∃ m ∈ A, a * m * b ≠ 0) (k : ℕ)
    (hPI : ∀ x : Fin (2 * k + 1) → H →L[ℂ] H, (∀ i, x i ∈ A) → standardPolynomial x = 0)
    {a : H →L[ℂ] H} (ha : a ∈ A) (hsa : IsSelfAdjoint a) : (spectrum ℝ a).Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let lam : ℕ → ℝ := fun i => (e i : ℝ)
  have hlam_mem : ∀ i, lam i ∈ spectrum ℝ a := fun i => (e i).2
  have hlam_inj : Function.Injective lam := fun i j h => e.injective (Subtype.ext h)
  obtain ⟨δ, hδ, hδsep⟩ : ∃ δ > 0, ∀ i ≤ k, ∀ j ≤ k, i ≠ j → 2 * δ ≤ |lam i - lam j| := by
    let D : Finset ℝ := insert 1
      ((((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter
        (fun q => q.1 ≠ q.2)).image (fun q => |lam q.1 - lam q.2|))
    have hD : D.Nonempty := Finset.insert_nonempty _ _
    have hpos : 0 < D.min' hD := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact one_pos
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        have hq2 : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
        exact abs_pos.mpr (sub_ne_zero.mpr fun h => hq2 (hlam_inj h))
    refine ⟨D.min' hD / 2, by linarith, ?_⟩
    intro i hi j hj hij
    have : D.min' hD ≤ |lam i - lam j| := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, hij⟩, rfl⟩))
    linarith
  let f : ℕ → ℝ → ℝ := fun i s => max 0 (δ - |s - lam i|)
  have hforth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → ∀ s, f i s * f j s = 0 := by
    intro i hi j hj hij s
    have hsep := hδsep i hi j hj hij
    have htri : |lam i - lam j| ≤ |s - lam i| + |s - lam j| := by
      calc |lam i - lam j| = |(s - lam j) - (s - lam i)| := by ring_nf
        _ ≤ |s - lam j| + |s - lam i| := abs_sub _ _
        _ = _ := add_comm _ _
    by_cases h : δ ≤ |s - lam i|
    · simp only [f, max_eq_left (by linarith : δ - |s - lam i| ≤ 0), zero_mul]
    · have : δ ≤ |s - lam j| := by linarith
      simp only [f, max_eq_left (by linarith : δ - |s - lam j| ≤ 0), mul_zero]
  let F : ℕ → H →L[ℂ] H := fun i => cfc (f i) a
  apply false_of_orthogonal A hprime k hPI F
  · intro i _
    exact cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) (f i) ha
  · intro i _ hF
    have hcont : ContinuousOn (f i) (spectrum ℝ a) := by
      apply Continuous.continuousOn
      fun_prop
    have hmem : δ ∈ spectrum ℝ (F i) := by
      change δ ∈ spectrum ℝ (cfc (f i) a)
      rw [cfc_map_spectrum (f i) a]
      exact ⟨lam i, hlam_mem i, by simp [f, hδ.le]⟩
    rw [hF, spectrum.zero_eq] at hmem
    exact hδ.ne' hmem
  · intro i hi j hj hij
    change cfc (f i) a * cfc (f j) a = 0
    have hci : ContinuousOn (f i) (spectrum ℝ a) := by
      apply Continuous.continuousOn; fun_prop
    have hcj : ContinuousOn (f j) (spectrum ℝ a) := by
      apply Continuous.continuousOn; fun_prop
    rw [← cfc_mul (f i) (f j) a hci hcj]
    have : (fun s => f i s * f j s) = (0 : ℝ → ℝ) := funext (hforth i hi j hj hij)
    rw [this, cfc_zero]
  · intro i _
    exact cfc_predicate (f i) a

/-- A self-adjoint element `y` of `A` with `p y = y` for a self-adjoint `p` which is not a
multiple of `p` yields a projection `q ∈ A` with `p q = q`, `q ≠ 0` and `q ≠ p`: a spectral
projection of `y` for a nonzero point of its (finite) spectrum. -/
theorem exists_subprojection [Nontrivial H]
    (hprime : ∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ 0 → ∃ m ∈ A, a * m * b ≠ 0) (k : ℕ)
    (hPI : ∀ x : Fin (2 * k + 1) → H →L[ℂ] H, (∀ i, x i ∈ A) → standardPolynomial x = 0)
    {p y : H →L[ℂ] H} (hp : IsSelfAdjoint p) (hyA : y ∈ A) (hy : IsSelfAdjoint y)
    (hpy : p * y = y) (hne : ∀ c : ℂ, y ≠ c • p) :
    ∃ q ∈ A, IsSelfAdjoint q ∧ q * q = q ∧ p * q = q ∧ q ≠ 0 ∧ q ≠ p := by
  have hfin := spectrum_finite A hprime k hPI hyA hy
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ y) := fun g => hfin.continuousOn g
  obtain ⟨lam, hlam, hlam0⟩ : ∃ lam ∈ spectrum ℝ y, lam ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne 0
    rw [zero_smul]
    calc y = cfc (id : ℝ → ℝ) y := (cfc_id ℝ y).symm
      _ = cfc (0 : ℝ → ℝ) y := cfc_congr fun s hs => by simp [hcon s hs]
      _ = 0 := cfc_zero ℝ y
  let g : ℝ → ℝ := fun s => if s = lam then 1 else 0
  set q := cfc g y with hq
  have hyq : y * q = (lam : ℂ) • q := by
    calc y * q = cfc (id : ℝ → ℝ) y * cfc g y := by rw [cfc_id ℝ y]
      _ = cfc (fun s => id s * g s) y := (cfc_mul _ _ y (hcont _) (hcont _)).symm
      _ = cfc (fun s => lam * g s) y := cfc_congr fun s _ => by
          by_cases hs : s = lam <;> simp [g, hs]
      _ = lam • q := cfc_const_mul lam g y (hcont _)
      _ = (lam : ℂ) • q := (Complex.coe_smul lam q).symm
  refine ⟨q, cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) g hyA, cfc_predicate g y, ?_, ?_, ?_, ?_⟩
  · rw [hq, ← cfc_mul g g y (hcont _) (hcont _)]
    apply cfc_congr
    intro s _
    by_cases hs : s = lam <;> simp [g, hs]
  · have : q = y * cfc (fun s => lam⁻¹ * g s) y := by
      calc q = cfc (fun s => id s * (lam⁻¹ * g s)) y := cfc_congr fun s _ => by
            by_cases hs : s = lam
            · simp [g, hs, hlam0]
            · simp [g, hs]
        _ = cfc (id : ℝ → ℝ) y * cfc (fun s => lam⁻¹ * g s) y :=
            cfc_mul _ _ y (hcont _) (hcont _)
        _ = y * cfc (fun s => lam⁻¹ * g s) y := by rw [cfc_id ℝ y]
    rw [this, ← mul_assoc, hpy]
  · intro hq0
    have h1 : (1 : ℝ) ∈ spectrum ℝ q := by
      rw [hq, cfc_map_spectrum g y (hf := hcont _)]
      exact ⟨lam, hlam, by simp [g]⟩
    rw [hq0, spectrum.zero_eq] at h1
    exact one_ne_zero h1
  · intro hqp
    have hyp : y * p = y := by
      have := congrArg star hpy
      rwa [star_mul, hp.star_eq, hy.star_eq] at this
    apply hne lam
    rw [← hyp, ← hqp, hyq]

/-- A closed prime star subalgebra of `H →L[ℂ] H` containing `1` and satisfying `s_{2k+1}`
contains a projection `p ≠ 0` such that every self-adjoint `y ∈ A` with `p y = y` is a multiple
of `p`. -/
theorem exists_minimal_projection [Nontrivial H]
    (hprime : ∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ 0 → ∃ m ∈ A, a * m * b ≠ 0) (k : ℕ)
    (hPI : ∀ x : Fin (2 * k + 1) → H →L[ℂ] H, (∀ i, x i ∈ A) → standardPolynomial x = 0) :
    ∃ p ∈ A, IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
      ∀ y ∈ A, IsSelfAdjoint y → p * y = y → ∃ c : ℂ, y = c • p := by
  have key : ∀ j : ℕ, ∀ p ∈ A, IsSelfAdjoint p → p * p = p → p ≠ 0 →
      (∃ p ∈ A, IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ∀ y ∈ A, IsSelfAdjoint y → p * y = y → ∃ c : ℂ, y = c • p) ∨
      ∃ F : ℕ → H →L[ℂ] H, (∀ i ≤ j, F i ∈ A ∧ IsSelfAdjoint (F i) ∧ F i * F i = F i ∧
        F i ≠ 0 ∧ p * F i = F i) ∧ ∀ i ≤ j, ∀ i' ≤ j, i ≠ i' → F i * F i' = 0 := by
    intro j
    induction j with
    | zero =>
      intro p hpA hp hpp hp0
      right
      exact ⟨fun _ => p, fun i _ => ⟨hpA, hp, hpp, hp0, hpp⟩, fun i hi i' hi' hii' => by omega⟩
    | succ j ih =>
      intro p hpA hp hpp hp0
      by_cases hgood : ∀ y ∈ A, IsSelfAdjoint y → p * y = y → ∃ c : ℂ, y = c • p
      · exact Or.inl ⟨p, hpA, hp, hpp, hp0, hgood⟩
      push Not at hgood
      obtain ⟨y, hyA, hy, hpy, hne⟩ := hgood
      obtain ⟨q, hqA, hq, hqq, hpq, hq0, hqp⟩ :=
        exists_subprojection A hprime k hPI hp hyA hy hpy hne
      rcases ih q hqA hq hqq hq0 with h | ⟨F, hF, horth⟩
      · exact Or.inl h
      right
      have hqp' : q * p = q := by
        have := congrArg star hpq
        rwa [star_mul, hp.star_eq, hq.star_eq] at this
      have hFq : ∀ i ≤ j, F i * q = F i := fun i hi => by
        have := congrArg star (hF i hi).2.2.2.2
        rwa [star_mul, hq.star_eq, (hF i hi).2.1.star_eq] at this
      have hpF : ∀ i ≤ j, p * F i = F i := fun i hi => by
        rw [← (hF i hi).2.2.2.2, ← mul_assoc, hpq]
      have hFp : ∀ i ≤ j, F i * p = F i := fun i hi => by
        have := congrArg star (hpF i hi)
        rwa [star_mul, hp.star_eq, (hF i hi).2.1.star_eq] at this
      refine ⟨fun i => if i ≤ j then F i else p - q, ?_, ?_⟩
      · intro i hi
        by_cases hij : i ≤ j
        · simp only [hij, ite_true]
          exact ⟨(hF i hij).1, (hF i hij).2.1, (hF i hij).2.2.1, (hF i hij).2.2.2.1, hpF i hij⟩
        · simp only [hij, ite_false]
          refine ⟨A.sub_mem hpA hqA, hp.sub hq, ?_, sub_ne_zero.mpr (Ne.symm hqp), ?_⟩
          · rw [sub_mul, mul_sub, mul_sub, hpp, hpq, hqp', hqq, sub_self, sub_zero]
          · rw [mul_sub, hpp, hpq]
      · intro i hi i' hi' hii'
        by_cases h1 : i ≤ j <;> by_cases h2 : i' ≤ j
        · simp only [h1, h2, ite_true]
          exact horth i h1 i' h2 hii'
        · simp only [h1, h2, ite_true, ite_false]
          rw [mul_sub, hFp i h1, hFq i h1, sub_self]
        · simp only [h1, h2, ite_true, ite_false]
          rw [sub_mul, hpF i' h2, (hF i' h2).2.2.2.2, sub_self]
        · exfalso
          omega
  rcases key k 1 A.one_mem (IsSelfAdjoint.one _) (one_mul 1) one_ne_zero with h | ⟨F, hF, horth⟩
  · exact h
  · exact (false_of_orthogonal A hprime k hPI F (fun i hi => (hF i hi).1)
      (fun i hi => (hF i hi).2.2.2.1) horth (fun i hi => (hF i hi).2.1)).elim

omit hA in
/-- For a projection `p ∈ A` as in `exists_minimal_projection`, `p z p ∈ ℂ p` for every
`z ∈ A`. -/
theorem corner_eq_smul {p : H →L[ℂ] H} (hpA : p ∈ A) (hp : IsSelfAdjoint p) (hpp : p * p = p)
    (hgood : ∀ y ∈ A, IsSelfAdjoint y → p * y = y → ∃ c : ℂ, y = c • p)
    {z : H →L[ℂ] H} (hz : z ∈ A) : ∃ c : ℂ, p * z * p = c • p := by
  have hcorner : ∀ u : H →L[ℂ] H, p * (p * u * p) = p * u * p := fun u => by
    rw [← mul_assoc, ← mul_assoc, hpp]
  have hsa1 : IsSelfAdjoint (p * (z + star z) * p) := by
    have := (IsSelfAdjoint.add_star_self z).conjugate p
    rwa [hp.star_eq] at this
  have hsa2' : IsSelfAdjoint (Complex.I • (z - star z)) := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have hsa2 : IsSelfAdjoint (p * (Complex.I • (z - star z)) * p) := by
    have := hsa2'.conjugate p
    rwa [hp.star_eq] at this
  obtain ⟨c1, h1⟩ := hgood _ (mul_mem (mul_mem hpA (add_mem hz (star_mem hz))) hpA)
    hsa1 (hcorner _)
  obtain ⟨c2, h2⟩ := hgood _ (mul_mem (mul_mem hpA (A.smul_mem
    (sub_mem hz (star_mem hz)) _)) hpA) hsa2 (hcorner _)
  refine ⟨(c1 - Complex.I * c2) / 2, ?_⟩
  have key : (2 : ℂ) • (p * z * p) = p * (z + star z) * p -
      Complex.I • (p * (Complex.I • (z - star z)) * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_smul, Complex.I_mul_I]
    module
  rw [h1, h2] at key
  have : p * z * p = (2 : ℂ)⁻¹ • ((2 : ℂ) • (p * z * p)) := by
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [this, key]
  module

end Prime

/-- **A nonzero finite-dimensional invariant subspace.** Let `𝔅` be a star subalgebra of
`H →L[ℂ] H` (`H` a nonzero Hilbert space) and `S` a set of operators commuting with `𝔅` such
that the only closed subspaces invariant under `𝔅` and `S` are `⊥` and `⊤`. If every simple
left `𝔅`-module `𝔅 ⧸ 𝔪` has dimension at most `N`, then some nonzero finite-dimensional
subspace of `H` is invariant under `𝔅`. -/
theorem exists_finiteDimensional_invariant [Nontrivial H]
    (𝔅 : StarSubalgebra ℂ (H →L[ℂ] H)) (S : Set (H →L[ℂ] H))
    (hS : ∀ s ∈ S, ∀ b ∈ 𝔅, s * b = b * s)
    (hirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ b ∈ 𝔅, ∀ x ∈ Q, b x ∈ Q) →
      (∀ s ∈ S, ∀ x ∈ Q, s x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (N : ℕ) (hN : ∀ 𝔪 : Ideal 𝔅, 𝔪.IsMaximal → Module.rank ℂ (𝔅 ⧸ 𝔪) ≤ N) :
    ∃ M : Submodule ℂ H, M ≠ ⊥ ∧ FiniteDimensional ℂ M ∧ ∀ b ∈ 𝔅, ∀ x ∈ M, b x ∈ M := by
  set A := 𝔅.topologicalClosure with hAdef
  have : IsClosed (A : Set (H →L[ℂ] H)) := 𝔅.isClosed_topologicalClosure
  have hprime := closure_prime 𝔅 S hS hirr
  set k := N * N with hk
  have hPI : ∀ x : Fin (2 * k + 1) → H →L[ℂ] H, (∀ i, x i ∈ A) → standardPolynomial x = 0 :=
    fun x hx => standardPolynomial_closure_eq_zero 𝔅 N hN (by omega) x hx
  obtain ⟨p, hpA, hp, hpp, hp0, hgood⟩ := exists_minimal_projection A hprime k hPI
  obtain ⟨ξ0, hξ0⟩ : ∃ ξ0, p ξ0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (ContinuousLinearMap.ext h)
  set ξ := p ξ0 with hξ
  have hpξ : p ξ = ξ := by
    rw [hξ, ← mul_apply_eq_comp, hpp]
  let ev : 𝔅 →ₗ[ℂ] H :=
    { toFun := fun b => (b : H →L[ℂ] H) ξ
      map_add' := fun b c => by simp
      map_smul' := fun c b => by simp }
  have hev : ∀ b, ev b = (b : H →L[ℂ] H) ξ := fun b => rfl
  refine ⟨LinearMap.range ev, ?_, ?_, ?_⟩
  · intro h
    have : ξ ∈ LinearMap.range ev := ⟨1, by simp [hev]⟩
    rw [h, Submodule.mem_bot] at this
    exact hξ0 this
  · have hrank : Module.rank ℂ (LinearMap.range ev) ≤ (k : ℕ) := by
      apply rank_le
      intro s hs
      by_contra hcard
      push Not at hcard
      let v : s → H := fun i => ((i : LinearMap.range ev) : H)
      have hv : LinearIndependent ℂ v :=
        hs.map' (LinearMap.range ev).subtype (Submodule.ker_subtype _)
      let W := Submodule.span ℂ (Set.range v)
      have hWfin : Module.finrank ℂ W = s.card := by
        rw [finrank_span_eq_card hv, Fintype.card_coe]
      have hWle : W ≤ LinearMap.range ev :=
        Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (i : LinearMap.range ev).2)
      have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
      let ob := stdOrthonormalBasis ℂ W
      have hβ : ∀ i, ∃ β : 𝔅, (β : H →L[ℂ] H) ξ = ((ob i : W) : H) := fun i => by
        obtain ⟨β, hβ⟩ := hWle (ob i).2
        exact ⟨β, hβ⟩
      choose β hβ using hβ
      let x : Fin (Module.finrank ℂ W) → H →L[ℂ] H := fun i => (β i : H →L[ℂ] H) * p
      have hxξ : ∀ i, x i ξ = ((ob i : W) : H) := fun i => by
        simp only [x, mul_apply_eq_comp, hpξ, hβ]
      have hxA : ∀ i, x i ∈ A := fun i => A.mul_mem (𝔅.le_topologicalClosure (β i).2) hpA
      have hinner : ∀ i j, ⟪((ob i : W) : H), ((ob j : W) : H)⟫_ℂ = if i = j then 1 else 0 := by
        intro i j
        rw [← Submodule.coe_inner]
        exact orthonormal_iff_ite.mp ob.orthonormal i j
      have hξne : ⟪ξ, ξ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ0
      have hxx : ∀ i j, i ≠ j → star (x i) * x j = 0 := by
        intro i j hij
        obtain ⟨c, hc⟩ := corner_eq_smul A hpA hp hpp hgood
          (z := star (β i : H →L[ℂ] H) * β j) (mul_mem (star_mem (𝔅.le_topologicalClosure (β i).2))
            (𝔅.le_topologicalClosure (β j).2))
        have heq : star (x i) * x j = c • p := by
          rw [← hc]
          simp only [x, star_mul, hp.star_eq, mul_assoc]
        have h1 : ⟪ξ, (star (x i) * x j) ξ⟫_ℂ = 0 := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right, hxξ, hxξ, hinner, ite_eq_right_iff.mpr
              fun h => absurd h hij]
        have h2 : ⟪ξ, (star (x i) * x j) ξ⟫_ℂ = c * ⟪ξ, ξ⟫_ℂ := by
          rw [heq, smul_apply, hpξ, inner_smul_right]
        have hc0 : c = 0 := by
          rw [h1] at h2
          exact (mul_eq_zero.mp h2.symm).resolve_right hξne
        rw [heq, hc0, zero_smul]
      let w : Fin (Module.finrank ℂ W) → H →L[ℂ] H := fun i => x i * star (x i)
      have hdim : ∀ i ≤ k, i < Module.finrank ℂ W := fun i hi => by omega
      let F : ℕ → H →L[ℂ] H := fun i =>
        if h : i < Module.finrank ℂ W then w ⟨i, h⟩ else 0
      apply false_of_orthogonal A hprime k hPI F
      · intro i hi
        simp only [F, w, hdim i hi, ↓reduceDIte]
        exact mul_mem (hxA _) (star_mem (hxA _))
      · intro i hi
        simp only [F, w, hdim i hi, ↓reduceDIte]
        rw [Ne, mul_star_self_eq_zero]
        intro hx0
        have h1 := hxξ ⟨i, hdim i hi⟩
        rw [hx0, zero_apply] at h1
        have hn : ‖((ob ⟨i, hdim i hi⟩ : W) : H)‖ = 1 := ob.orthonormal.1 _
        rw [← h1, norm_zero] at hn
        exact zero_ne_one hn
      · intro i hi j hj hij
        simp only [F, w, hdim i hi, hdim j hj, ↓reduceDIte]
        rw [mul_assoc, ← mul_assoc (star (x _)),
          hxx _ _ (fun h => hij (congrArg Fin.val h)), zero_mul, mul_zero]
      · intro i hi
        simp only [F, w, hdim i hi, ↓reduceDIte]
        exact IsSelfAdjoint.mul_star_self _
    exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  · rintro b hb _ ⟨c, rfl⟩
    exact ⟨⟨b, hb⟩ * c, rfl⟩

end Langlands.OperatorAlgebra
