import Langlands.Covering.KazhdanPatterson.CoverTwoBlockJacquetValues
import Langlands.Covering.KazhdanPatterson.CoverLeviInductionHom
import Langlands.Representation.Filtration.CentralEigenvalueExactSequence
import Langlands.Representation.Aubert.General.NormalizedInductionHermitianDuality

/-! # A strictly contracting side of a reducible two-block induction on a cover

Let `ρ` be an irreducible cuspidal representation, with central character `ω`, of the two-block
covered Levi `M̃_I`, `I = univ.erase a`, of a central cover of `GL_{s+1}(F)`. The geometric lemma
filters each Jacquet module `r_b i(ρ)` along a maximal standard parabolic. On a nonzero graded
piece isomorphic to the conjugate of `ρ` by `g`, the central fundamental element `z_b` acts by the
complex scalar `ω(g⁻¹ z_b g)`, by `conjugate_piece_action`. Let `α` be real exponents on the two
blocks, `α₁` and `α₂` their values, and suppose that the twist of `ρ` by the real block
determinant character `χ_α` has a unitary central character. Under `ϖ^n ≠ 1`,
`CoverTwoBlockJacquetValues` computes the norm of this scalar. Suppose moreover that
`(a + 1) α₁ + (s - a) α₂ = 0`, that `α₁ ≠ 0`, and that the normalized absolute value
`N = |ϖ^n|` satisfies `0 < N < 1` (so in particular `ϖ^n ≠ 1`). Then among the pieces of all the
`r_b i(ρ)`, at most one has a scalar of norm at least one. Hence, for a short exact sequence
`Y₁ ↪ i(ρ) ↠ Y₂`, all eigenvalues of all `z_b` on all `r_b Y₁`, or on all `r_b Y₂`, have norm
less than one. The uniqueness of the piece needs `α₁ ≠ 0`: with `α = 0`, the trivial character
of the diagonal torus of `GL₂(ℚ₃)` and `ϖ = 3`, both pieces of `r_0 i(ρ)` have scalar `1`. The
strict bound `N < 1` cannot be dropped from the conclusion, even with `ϖ^n ≠ 1`. Take the
degree-one cover of `GL₂(ℚ₃)`, `ϖ = -1`, `ρ = δ_B^{-1/2}` on the diagonal torus and
`α = (1/2, -1/2)`. Every other hypothesis holds, but `N = 1`. The element `z_0` lies over
`diag(-1, 1)` and acts by `1` on the nonzero Jacquet modules of the constants in `i(ρ)` and of the
quotient by them.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear (permutation)
open Aubert.General (conjugationFunctor conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u

section GradedAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (ϖ : Fˣ)

/-- The central fundamental element of `b` as an element of the covered Levi of `b`. -/
def kpFundamentalCentralLevi (b : Fin s) : kpStandardLevi σ (Finset.univ.erase b) :=
  ⟨kpFundamentalCentral σ ϖ b, kpFundamentalCentral_mem σ ϖ b⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The element `z_b` is central in the covered Levi of `b`. -/
theorem kpFundamentalCentralLevi_comm (b : Fin s) (m : kpStandardLevi σ (Finset.univ.erase b)) :
    kpFundamentalCentralLevi σ ϖ b * m = m * kpFundamentalCentralLevi σ ϖ b :=
  Subtype.ext (kpFundamentalCentral_commute_of_mem σ ϖ b m.2)

/-- On a piece isomorphic to the conjugate `ᵍρ` of a representation `ρ` of `M̃_I` with central
character `ω`, the central fundamental element `z_b` acts by `ω(g⁻¹ z_b g)`. -/
theorem conjugate_piece_action (a b : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (ω : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (z : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a))) (v : ρ),
        ρ.representation (z : kpStandardLevi σ (Finset.univ.erase a)) v = (ω z : ℂ) • v)
    {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase b) ↔
      g⁻¹ * x * g ∈ kpStandardLevi σ (Finset.univ.erase a))
    (P : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase b)))
    (φ : letI : TopologicalSpace σ.Extension := D.topology
      P ≅ (conjugationFunctor g hg).obj ρ) (v : P) :
    letI : TopologicalSpace σ.Extension := D.topology
    P.representation (kpFundamentalCentralLevi σ ϖ b) v =
      (ω ⟨_, conj_kpFundamentalCentral_mem_center σ ϖ a b hg⟩ : ℂ) • v := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have h1 := (SmoothRep.hom φ.hom).isIntertwining' (kpFundamentalCentralLevi σ ϖ b)
  have h2 := congrArg (fun f => f v) h1
  simp only [LinearMap.comp_apply] at h2
  have h3 : ((conjugationFunctor g hg).obj ρ).representation (kpFundamentalCentralLevi σ ϖ b)
      (SmoothRep.hom φ.hom v) =
      (ω ⟨_, conj_kpFundamentalCentral_mem_center σ ϖ a b hg⟩ : ℂ) • SmoothRep.hom φ.hom v :=
    hω ⟨_, conj_kpFundamentalCentral_mem_center σ ϖ a b hg⟩ _
  rw [← SmoothRep.hom_inv_hom_apply φ (P.representation _ v)]
  change SmoothRep.hom φ.inv ((SmoothRep.hom φ.hom).toLinearMap
    (P.representation (kpFundamentalCentralLevi σ ϖ b) v)) = _
  rw [h2]
  change SmoothRep.hom φ.inv (((conjugationFunctor g hg).obj ρ).representation
    (kpFundamentalCentralLevi σ ϖ b) (SmoothRep.hom φ.hom v)) = _
  rw [h3, map_smul, SmoothRep.hom_inv_hom_apply]

set_option maxHeartbeats 1000000 in
/-- **The pieces of the Jacquet module along `b`.** Let `ϖ^n ≠ 1`, and let `ρ` be an irreducible
cuspidal representation of `M̃_I`, `I = univ.erase a`, with central character `ω`, whose real
block determinant twist by `α` has a unitary central character. Suppose that the two numbers
`E₁ = (|ϖ^n|^{a+1})^{α₁}` and `E₂ = (|ϖ^n|^{s-a})^{α₂}` differ (this already excludes
`ϖ^n = 1`, which gives `E₁ = E₂ = 1`). The geometric-lemma filtration of
`r_b i ρ` has scalars `d j` by which `z_b` acts on the pieces. A nonzero scalar sits on an
irreducible piece and has norm `E₁⁻¹` with `b = a` or `E₂⁻¹` with `b + 1 = s - a`, and two pieces
with nonzero scalars of the same norm coincide. -/
theorem exists_jacquet_piece_values (hϖ : ϖ ^ n ≠ 1) (a b : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn (Finset.univ.erase a) ρ)
    (ω : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (z : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a))) (v : ρ),
        ρ.representation (z : kpStandardLevi σ (Finset.univ.erase a)) v = (ω z : ℂ) • v)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ.representation))
    (EA EB : ℝ)
    (hEA : (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (a.val + 1)) ^
        α (maximalShapeFirst a) = EA)
    (hEB : (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^ (s - a.val)) ^
        α (maximalShapeSecond a) = EB)
    (hE : EA ≠ EB) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (fs : ObjectRepFiltration
        ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj
          ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj
            ρ)).obj m) (d : Fin m → ℂ),
      (∀ j v, (fs.gradedRepresentation j).ρ (kpFundamentalCentralLevi σ ϖ b) v = d j • v) ∧
      (∀ j, d j ≠ 0 → (fs.gradedRepresentation j).ρ.IsIrreducible ∧
        ((b = a ∧ ‖d j‖ * EA = 1) ∨ (b.val + 1 = s - a.val ∧ ‖d j‖ * EB = 1))) ∧
      (∀ j j', d j ≠ 0 → d j' ≠ 0 → ‖d j‖ = ‖d j'‖ → j = j') ∧
      (∀ j, d j = 0 → Subsingleton (fs.smoothGradedObject j)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  obtain ⟨m, fs, full, g, hfull, hnon, hdist, -⟩ :=
    kpLeviCuspidalGeometricLemma F (s + 1) n σ D hn (Finset.univ.erase a) (Finset.univ.erase b)
      Finset.univ (Finset.subset_univ _) (Finset.subset_univ _) ρ hc
  obtain ⟨v₀, hv₀⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hρ
  have hgj : ∀ j, j ∈ full → ∀ x : σ.Extension, x ∈ kpStandardLevi σ (Finset.univ.erase b) ↔
      (g j)⁻¹ * x * g j ∈ kpStandardLevi σ (Finset.univ.erase a) :=
    fun j hj => (hfull j hj).2.2.choose
  have hiso : ∀ j (hj : j ∈ full), Nonempty (fs.smoothGradedObject j ≅
      (conjugationFunctor (g j) (hgj j hj)).obj ρ) :=
    fun j hj => (hfull j hj).2.2.choose_spec
  let d : Fin m → ℂ := fun j => if hj : j ∈ full then
    (ω ⟨_, conj_kpFundamentalCentral_mem_center σ ϖ a b (hgj j hj)⟩ : ℂ) else 0
  have hcard : (Finset.univ.erase a).card = (Finset.univ.erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _)]
  have hsub : ∀ j, j ∉ full → Subsingleton (fs.smoothGradedObject j) := by
    intro j hj
    rcases hnon j hj with h | ⟨J', hJ', hJ'card, -⟩
    · exact h
    · exact absurd (hJ'card.trans hcard) (Finset.card_lt_card hJ').ne
  have hfull_of : ∀ j, d j ≠ 0 → j ∈ full := by
    intro j hj
    by_contra h
    exact hj (dite_eq_right h)
  have hval : ∀ j (hj : j ∈ full), ∃ w : Equiv.Perm (Fin (s + 1)),
      projection σ (g j) = permutation (s + 1) F w := fun j hj => (hfull j hj).2.1
  refine ⟨m, fs, d, ?_, ?_, ?_, ?_⟩
  · intro j v
    by_cases hj : j ∈ full
    · obtain ⟨φ⟩ := hiso j hj
      have := conjugate_piece_action σ D ϖ a b ρ ω hω (hgj j hj) _ φ v
      simp only [d, dite_eq_left hj]
      exact this
    · have : Subsingleton (fs.smoothGradedObject j) := hsub j hj
      have hv : v = 0 := Subsingleton.elim (α := fs.smoothGradedObject j) v 0
      rw [hv, map_zero, smul_zero]
  · intro j hj
    have hjf := hfull_of j hj
    obtain ⟨φ⟩ := hiso j hjf
    refine ⟨?_, ?_⟩
    · have hconj : ((conjugationFunctor (g j) (hgj j hjf)).obj ρ).representation.IsIrreducible :=
        (isIrreducible_conjugationFunctor_obj_iff _ (hgj j hjf) ρ).mpr hρ
      exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv
        (SmoothRep.equivOfIso φ)).mpr hconj
    · obtain ⟨w, hw⟩ := hval j hjf
      have key := norm_centralCharacter_conj_kpFundamentalCentral σ D ϖ hϖ a b ρ.representation
        ω hω α c hv₀ hw (hgj j hjf)
      simp only [d, dite_eq_left hjf]
      rcases key with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
      · rw [hEA] at h2
        exact Or.inl ⟨h1, h2⟩
      · rw [hEB] at h2
        exact Or.inr ⟨h1, h2⟩
  · intro j j' hj hj' hnorm
    have hjf := hfull_of j hj
    have hjf' := hfull_of j' hj'
    obtain ⟨w, hw⟩ := hval j hjf
    obtain ⟨w', hw'⟩ := hval j' hjf'
    have key := norm_centralCharacter_conj_kpFundamentalCentral σ D ϖ hϖ a b ρ.representation
      ω hω α c hv₀ hw (hgj j hjf)
    have key' := norm_centralCharacter_conj_kpFundamentalCentral σ D ϖ hϖ a b ρ.representation
      ω hω α c hv₀ hw' (hgj j' hjf')
    simp only [d, dite_eq_left hjf, dite_eq_left hjf'] at hnorm
    apply hdist j hjf j' hjf'
    rcases key with ⟨-, hk, h2⟩ | ⟨-, hk, h2⟩ <;> rcases key' with ⟨-, hk', h2'⟩ | ⟨-, hk', h2'⟩
    · exact inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal σ ϖ a b _
        (fundamentalDiagonal_separates ϖ hϖ a) hw hw' hk hk'
    · exfalso
      apply hE
      rw [hnorm, hEA] at h2
      rw [hEB] at h2'
      have hpos : ‖(ω ⟨_, conj_kpFundamentalCentral_mem_center σ ϖ a b (hgj j' hjf')⟩ : ℂ)‖ ≠ 0 :=
        by simp
      exact mul_left_cancel₀ hpos (h2.trans h2'.symm)
    · exfalso
      apply hE
      rw [hnorm, hEB] at h2
      rw [hEA] at h2'
      have hpos : ‖(ω ⟨_, conj_kpFundamentalCentral_mem_center σ ϖ a b (hgj j' hjf')⟩ : ℂ)‖ ≠ 0 :=
        by simp
      exact (mul_left_cancel₀ hpos (h2.trans h2'.symm)).symm
    · exact inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal σ ϖ a b _
        (swappedDiagonal_separates ϖ hϖ a) hw hw' hk hk'
  · intro j hj0
    by_cases hj : j ∈ full
    · exfalso
      simp only [d, dite_eq_left hj] at hj0
      exact Units.ne_zero _ hj0
    · exact hsub j hj

end GradedAction

section RealExponents

/-- Under the normalization `k₁ x₁ + k₂ x₂ = 0`, the numbers `(N^{k₁})^{x₁}` and `(N^{k₂})^{x₂}` are
inverse to each other. -/
theorem rpow_pow_mul_rpow_pow_eq_one {N : ℝ} (hN : 0 < N) (k₁ k₂ : ℕ) (x₁ x₂ : ℝ)
    (h : (k₁ : ℝ) * x₁ + (k₂ : ℝ) * x₂ = 0) :
    (N ^ k₁) ^ x₁ * (N ^ k₂) ^ x₂ = 1 := by
  rw [← Real.rpow_natCast_mul hN.le, ← Real.rpow_natCast_mul hN.le, ← Real.rpow_add hN, h,
    Real.rpow_zero]

/-- For `0 < N < 1`, `(N^k)^x ≠ 1` when `k > 0` and `x ≠ 0`. -/
theorem rpow_pow_ne_one {N : ℝ} (hN : 0 < N) (hN1 : N < 1) {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : x ≠ 0) : (N ^ k) ^ x ≠ 1 := by
  rw [← Real.rpow_natCast_mul hN.le]
  intro h
  have hlog := congrArg Real.log h
  rw [Real.log_rpow hN, Real.log_one] at hlog
  have hlogN : Real.log N ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hN hN1.ne
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact (mul_ne_zero (mul_ne_zero hk' hx) hlogN) hlog

/-- The bad type. Let `E₁ E₂ = 1` with `E₁ > 0` and `E₁ ≠ 1`. If `x ≥ 1` and `x E₁ = 1` (under
`P`) or `x E₂ = 1` (under `Q`), then either `E₁ < 1` and the first alternative holds, or
`E₁ > 1` and the second holds. -/
theorem bad_alternative {E₁ E₂ x : ℝ} (hE₁ : 0 < E₁) (hprod : E₁ * E₂ = 1) (hE₁1 : E₁ ≠ 1)
    (hx : 1 ≤ x) {P Q : Prop} (h : (P ∧ x * E₁ = 1) ∨ (Q ∧ x * E₂ = 1)) :
    (E₁ < 1 ∧ P ∧ x * E₁ = 1) ∨ (1 < E₁ ∧ Q ∧ x * E₂ = 1) := by
  rcases h with ⟨hP, h1⟩ | ⟨hQ, h2⟩
  · left
    refine ⟨lt_of_le_of_ne ?_ hE₁1, hP, h1⟩
    nlinarith
  · right
    refine ⟨?_, hQ, h2⟩
    have hE₂ : 0 < E₂ := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hE₂le : E₂ ≤ 1 := by nlinarith
    rcases lt_or_eq_of_le hE₂le with hlt | heq
    · nlinarith
    · exact absurd (by rw [heq, mul_one] at hprod; exact hprod) hE₁1

end RealExponents

section Choice

open _root_.Polynomial

/-- An eigenvalue of `z` on a representation killed by `∏ j, (X - d j)` evaluated at `z` is one
of the `d j`. -/
theorem exists_eq_of_eigen_prod {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V]
    [Module k V] (τ : Representation k G V) (z : G) {m : ℕ} (d : Fin m → k)
    (hp : aeval (τ z) (∏ j, (X - C (d j))) = 0) {v : V} (hv : v ≠ 0) {e : k}
    (he : τ z v = e • v) : ∃ j, e = d j := by
  have h := CentralEigenspaceSplitting.eval_eq_zero_of_genEigenvector (ρ := τ) z _ hp e 1 hv
    (by simp [he])
  rw [eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj⟩

/-- **Choice of a strictly contracting side, abstractly.** For each index `b`, a central element
`z b` acts on the pieces of a filtration of `A b` by scalars `d b j`. Suppose that the scalars of
norm at least one all occur at a single index, at a single piece there, and that this piece is
irreducible. For an injective `f b : R₁ b → A b` and a surjective `g b : A b → R₂ b` with zero
composite, either every eigenvalue of every `z b` on every `R₁ b`, or every eigenvalue of every
`z b` on every `R₂ b`, has norm less than one. -/
theorem eigen_strict_side.{uι, uG, uA, uV₁, uV₂} {ι : Type uι} {G : ι → Type uG}
    [∀ b, Monoid (G b)] (z : ∀ b, G b) (hz : ∀ b (h : G b), z b * h = h * z b)
    (A : ∀ b, Rep.{uA} ℂ (G b)) (m : ι → ℕ) (fs : ∀ b, ObjectRepFiltration (A b) (m b))
    (d : ∀ b, Fin (m b) → ℂ)
    (hgr : ∀ b j v, ((fs b).gradedRepresentation j).ρ (z b) v = d b j • v)
    (hbad : ∀ b b' j j', 1 ≤ ‖d b j‖ → 1 ≤ ‖d b' j'‖ → b = b')
    (huniq : ∀ b j j', 1 ≤ ‖d b j‖ → 1 ≤ ‖d b j'‖ → j = j')
    (hirr : ∀ b j, 1 ≤ ‖d b j‖ → ((fs b).gradedRepresentation j).ρ.IsIrreducible)
    {V₁ : ι → Type uV₁} {V₂ : ι → Type uV₂} [∀ b, AddCommGroup (V₁ b)] [∀ b, Module ℂ (V₁ b)]
    [∀ b, AddCommGroup (V₂ b)] [∀ b, Module ℂ (V₂ b)]
    (ρ₁ : ∀ b, Representation ℂ (G b) (V₁ b)) (ρ₂ : ∀ b, Representation ℂ (G b) (V₂ b))
    (f : ∀ b, (ρ₁ b).IntertwiningMap (A b).ρ) (hf : ∀ b, Function.Injective (f b))
    (g : ∀ b, (A b).ρ.IntertwiningMap (ρ₂ b)) (hg : ∀ b, Function.Surjective (g b))
    (hgf : ∀ b u, g b (f b u) = 0) :
    (∀ b (e : ℂ) (v : V₁ b), v ≠ 0 → ρ₁ b (z b) v = e • v → ‖e‖ < 1) ∨
      (∀ b (e : ℂ) (v : V₂ b), v ≠ 0 → ρ₂ b (z b) v = e • v → ‖e‖ < 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  push Not at h₁ h₂
  obtain ⟨b₁, e₁, v₁, hv₁, he₁, hn₁⟩ := h₁
  obtain ⟨b₂, e₂, v₂, hv₂, he₂, hn₂⟩ := h₂
  have hp : ∀ b, aeval ((A b).ρ (z b)) (∏ j, (X - C (d b j))) = 0 :=
    fun b => CentralEigenspaceSplitting.aeval_prod_eq_zero (fs b) (z b) (d b) (hgr b)
  have hw₁ : f b₁ v₁ ≠ 0 := fun h => hv₁ (hf b₁ (h.trans (map_zero _).symm))
  have hev₁ : (A b₁).ρ (z b₁) (f b₁ v₁) = e₁ • f b₁ v₁ := by
    rw [← Representation.IntertwiningMap.isIntertwining, he₁, map_smul]
  obtain ⟨j₁, hj₁⟩ := exists_eq_of_eigen_prod _ _ (d b₁) (hp b₁) hw₁ hev₁
  obtain ⟨j₂, hj₂⟩ := exists_eq_of_eigen_prod _ _ (d b₂)
    (CentralEigenspaceSplitting.aeval_eq_zero_of_surjective _ (hg b₂) _ _ (hp b₂)) hv₂ he₂
  have hb := hbad b₁ b₂ j₁ j₂ (hj₁ ▸ hn₁) (hj₂ ▸ hn₂)
  subst hb
  have hj := huniq b₁ j₁ j₂ (hj₁ ▸ hn₁) (hj₂ ▸ hn₂)
  subst hj
  have hdj : ∀ j, j ≠ j₁ → d b₁ j ≠ d b₁ j₁ := by
    intro j hjne heq
    exact hjne (huniq b₁ j j₁ (heq ▸ hj₁ ▸ hn₁) (hj₁ ▸ hn₁))
  exact CentralEigenspaceSplitting.not_eigenvalue_sub_and_quotient (fs b₁) (z b₁) (hz b₁)
    (d b₁) (hgr b₁) j₁ hdj (hirr b₁ j₁ (hj₁ ▸ hn₁)) (ρ₁ b₁) (ρ₂ b₁) (f b₁) (hf b₁) (g b₁)
    (hg b₁) (hgf b₁) hv₁ (hj₁ ▸ he₁) hv₂ (hj₂ ▸ he₂)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (ϖ : Fˣ)

set_option maxHeartbeats 2000000 in
/-- **A strictly contracting side.** Let `ρ` be an irreducible cuspidal representation of the
two-block covered Levi `M̃_I`, `I = univ.erase a`, with central character `ω`, whose real block
determinant twist by `α` has a unitary central character, normalized by
`(a + 1) α₁ + (s - a) α₂ = 0` with `α₁ ≠ 0`. Assume `ϖ^n ≠ 1` and that the normalized absolute
value `N = |ϖ^n|` satisfies `0 < N < 1`. For a short exact sequence
`Y₁ ↪ i ρ ↠ Y₂` of representations of the whole cover, either on every Jacquet module
`r_b Y₁` or on every `r_b Y₂` all eigenvalues of `z_b` have norm `< 1`. -/
theorem exists_strict_side (hϖ : ϖ ^ n ≠ 1)
    (hN0 : 0 < LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F))
    (hN1 : LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) < 1) (a : Fin s)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ (Finset.univ.erase a)))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn (Finset.univ.erase a) ρ)
    (ω : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      ∀ (z : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a))) (v : ρ),
        ρ.representation (z : kpStandardLevi σ (Finset.univ.erase a)) v = (ω z : ℂ) • v)
    (α : Fin (maximalShape a).length → ℝ)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter
        (twist (coveredLeviBlockRealPowerCharacter (maximalShape a) σ α) ρ.representation))
    (hα : ((a.val + 1 : ℕ) : ℝ) * α (maximalShapeFirst a) +
      ((s - a.val : ℕ) : ℝ) * α (maximalShapeSecond a) = 0)
    (hα0 : α (maximalShapeFirst a) ≠ 0)
    (Y₁ Y₂ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (i : letI : TopologicalSpace σ.Extension := D.topology
      Y₁ ⟶ (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ)
    (q : letI : TopologicalSpace σ.Extension := D.topology
      (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ ⟶ Y₂)
    (hi : letI : TopologicalSpace σ.Extension := D.topology
      Function.Injective (SmoothRep.hom i))
    (hq : letI : TopologicalSpace σ.Extension := D.topology
      Function.Surjective (SmoothRep.hom q))
    (hex : letI : TopologicalSpace σ.Extension := D.topology
      LinearMap.range (SmoothRep.hom i).toLinearMap =
        LinearMap.ker (SmoothRep.hom q).toLinearMap) :
    letI : TopologicalSpace σ.Extension := D.topology
    (∀ (b : Fin s) (e : ℂ)
        (v : (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y₁),
        v ≠ 0 → ((kpLeviJacquet.{u, u} σ D hn
          (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y₁).representation
            (kpFundamentalCentralLevi σ ϖ b) v = e • v → ‖e‖ < 1) ∨
    (∀ (b : Fin s) (e : ℂ)
        (v : (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y₂),
        v ≠ 0 → ((kpLeviJacquet.{u, u} σ D hn
          (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y₂).representation
            (kpFundamentalCentralLevi σ ϖ b) v = e • v → ‖e‖ < 1) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨EA, hEAdef⟩ : ∃ x : ℝ, (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^
      (a.val + 1)) ^ α (maximalShapeFirst a) = x := ⟨_, rfl⟩
  obtain ⟨EB, hEBdef⟩ : ∃ x : ℝ, (LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ^
      (s - a.val)) ^ α (maximalShapeSecond a) = x := ⟨_, rfl⟩
  have hEA0 : 0 < EA := hEAdef ▸ Real.rpow_pos_of_pos (pow_pos hN0 _) _
  have hprod : EA * EB = 1 := hEAdef ▸ hEBdef ▸ rpow_pow_mul_rpow_pow_eq_one hN0 _ _ _ _ hα
  have hEA1 : EA ≠ 1 := hEAdef ▸ rpow_pow_ne_one hN0 hN1 (Nat.succ_pos _) hα0
  have hE : EA ≠ EB := by
    intro h
    apply hEA1
    have h2 : EA * EA = 1 := by
      rw [← h] at hprod
      exact hprod
    rcases mul_self_eq_one_iff.mp h2 with h3 | h3
    · exact h3
    · linarith
  have hEB0 : EB ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact zero_ne_one hprod
  -- Exactness of the Jacquet functors.
  have hexact : ∀ b : Fin s,
      Function.Injective (SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map i)) ∧
      (∀ u, SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map q)
          (SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
            (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map i) u) = 0) ∧
      Function.Surjective (SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map q)) := by
    intro b
    obtain ⟨h1, h2, h3⟩ := kpLeviJacquet_mapsShortExactIntertwiners σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))
      (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn _ _) Y₁ _ Y₂ i q hi hq hex
    refine ⟨h1, fun u => ?_, h3⟩
    have hmem : SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
        (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map i) u ∈
        LinearMap.range (SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
          (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map i)).toLinearMap := ⟨u, rfl⟩
    rw [h2] at hmem
    exact hmem
  -- The type of a bad eigenvalue.
  have htype : ∀ (b : Fin s) (m : ℕ) (d : Fin m → ℂ),
      (∀ j, d j ≠ 0 → ((b = a ∧ ‖d j‖ * EA = 1) ∨ (b.val + 1 = s - a.val ∧ ‖d j‖ * EB = 1))) →
      ∀ j, 1 ≤ ‖d j‖ → (EA < 1 ∧ b = a ∧ ‖d j‖ * EA = 1) ∨
        (1 < EA ∧ b.val + 1 = s - a.val ∧ ‖d j‖ * EB = 1) := by
    intro b m d hd j hj
    have hne : d j ≠ 0 := by
      intro h
      rw [h, norm_zero] at hj
      linarith
    exact bad_alternative hEA0 hprod hEA1 hj (hd j hne)
  choose m fs d hgr hval huniq _hzero using fun b : Fin s =>
    exists_jacquet_piece_values σ D hn ϖ hϖ a b ρ hρ hc ω hω α c EA EB hEAdef hEBdef hE
  have hne : ∀ b j, 1 ≤ ‖d b j‖ → d b j ≠ 0 := by
    intro b j hj h
    rw [h, norm_zero] at hj
    linarith
  have hbadtype : ∀ b j, 1 ≤ ‖d b j‖ → (EA < 1 ∧ b = a ∧ ‖d b j‖ * EA = 1) ∨
      (1 < EA ∧ b.val + 1 = s - a.val ∧ ‖d b j‖ * EB = 1) :=
    fun b j hj => htype b (m b) (d b) (fun j hj => (hval b j hj).2) j hj
  refine eigen_strict_side (fun b => kpFundamentalCentralLevi σ ϖ b)
    (fun b => kpFundamentalCentralLevi_comm σ ϖ b)
    (fun b => ((kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj
        ((kpLeviInduction.{u, u} σ D hn
          (Finset.subset_univ (Finset.univ.erase a : Finset (Fin (s + 1 - 1))))).obj ρ)).obj)
    m fs d hgr ?_ ?_ ?_
    (fun b => ((kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y₁).representation)
    (fun b => ((kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj Y₂).representation)
    (fun b => SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map i))
    (fun b => (hexact b).1)
    (fun b => SmoothRep.hom ((kpLeviJacquet.{u, u} σ D hn
      (Finset.subset_univ (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).map q))
    (fun b => (hexact b).2.2) (fun b => (hexact b).2.1)
  · intro b b' j j' hj hj'
    apply Fin.ext
    rcases hbadtype b j hj with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
      rcases hbadtype b' j' hj' with ⟨h1', h2', -⟩ | ⟨h1', h2', -⟩
    · rw [h2, h2']
    · linarith
    · linarith
    · omega
  · intro b j j' hj hj'
    apply huniq b j j' (hne b j hj) (hne b j' hj')
    rcases hbadtype b j hj with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;>
      rcases hbadtype b j' hj' with ⟨h1', -, h3'⟩ | ⟨h1', -, h3'⟩
    · exact mul_right_cancel₀ hEA0.ne' (h3.trans h3'.symm)
    · linarith
    · linarith
    · exact mul_right_cancel₀ hEB0 (h3.trans h3'.symm)
  · intro b j hj
    exact (hval b j (hne b j hj)).1

end Choice

end Langlands.KazhdanPatterson
