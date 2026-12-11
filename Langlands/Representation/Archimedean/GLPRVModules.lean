import Langlands.Representation.Archimedean.GLPRVRep

/-!
# Lowest weight vectors in finite-dimensional modules

For a finite-dimensional module `M` over `U(𝔤𝔩_n(ℂ))`:
* only finitely many weights occur, and root vectors act nilpotently on weight vectors;
* a lowest weight vector `v ≠ 0` of weight `μ` has `μ_{i+1} - μ_i = m_i ∈ ℕ` and
  `E_{i,i+1}^{m_i+1} v = 0`;
* a nonzero submodule contains a lowest weight vector, provided generalized weight vectors of `M`
  are weight vectors;
* a lowest weight vector `w ≠ 0` of weight `ξ` gives an injective module map
  `Q(ξ) → M`, `qgen ↦ w`, and a highest weight vector of weight `ξ ∘ rev`.
Moreover the generator of `Q(ξ)` is nonzero.
-/

noncomputable section

namespace Langlands.Archimedean.GLPRV

open Langlands.Archimedean.VermaPBW Langlands.Algebra.UniversalEnveloping Kostant

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

variable {M : Type*} [AddCommGroup M] [Module (VermaGL.glU n) M] [Module ℂ M]
  [IsScalarTower ℂ (VermaGL.glU n) M]

/-! ## Weights of finite-dimensional modules -/

theorem finite_wtSet [Module.Finite ℂ M] :
    {χ : Fin n → ℂ | jointSpace (M := M) χ ≠ ⊥}.Finite := by
  have := (iSupIndep_jointSpace (n := n) (M := M)).fintypeNeBotOfFiniteDimensional
  exact Set.finite_coe_iff.mp (Finite.of_fintype {χ // jointSpace (M := M) χ ≠ ⊥})

theorem jointSpace_ne_bot {μ : Fin n → ℂ} {v : M} (hv0 : v ≠ 0) (hv : IsWt μ v) :
    jointSpace (M := M) μ ≠ ⊥ := by
  intro h
  have hm := mem_jointSpace_of_isWt hv
  rw [h, Submodule.mem_bot] at hm
  exact hv0 hm

/-- Root vectors act nilpotently on the weight vectors of a finite-dimensional module. -/
theorem exists_pow_eU_smul_eq_zero [Module.Finite ℂ M] {a b : Fin n} (hab : a ≠ b)
    {μ : Fin n → ℂ} {v : M} (hv : IsWt μ v) : ∃ N : ℕ, eU a b ^ N • v = 0 := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective fun t : ℕ =>
      μ + (t : ℂ) • (Pi.single a 1 - Pi.single b 1 : Fin n → ℂ) := by
    intro s t hst
    have := congrFun hst a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab, smul_eq_mul, sub_zero, mul_one, add_right_inj, Nat.cast_inj] at this
    exact this
  exact Set.infinite_of_injective_forall_mem hinj
    (fun t => jointSpace_ne_bot (hcon t) (hv.pow_eU_smul a b t)) (finite_wtSet (M := M))

/-- **Lowest weight vectors in finite-dimensional modules.** -/
theorem lowest_gap [Module.Finite ℂ M] {μ : Fin n → ℂ} {v : M} (hv0 : v ≠ 0)
    (hlow : ∀ p q : Fin n, q < p → eU p q • v = 0) (hv : IsWt μ v) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) : ∃ m : ℕ, μ j = μ i + m ∧ eU i j ^ (m + 1) • v = 0 := by
  have hne : j ≠ i := fun h => by rw [h] at hij; omega
  have hlt : i < j := by rw [Fin.lt_def]; omega
  obtain ⟨m, hm, -, hzero⟩ := primitive_string (eU j i) (eU i j) (eU j j - eU i i) (sl2_hxy hne)
    (sl2_hhy hne) v hv0 (μ j - μ i) (hlow j i hlt)
    (by rw [sub_smul, hv j, hv i, ← sub_smul]) (exists_pow_eU_smul_eq_zero hne.symm hv)
  exact ⟨m, by linear_combination hm, hzero⟩

theorem exists_lowest_data [Module.Finite ℂ M] {μ : Fin n → ℂ} {v : M} (hv0 : v ≠ 0)
    (hlow : ∀ p q : Fin n, q < p → eU p q • v = 0) (hv : IsWt μ v) :
    ∃ k : Fin n → ℕ, (∀ i j : Fin n, (j : ℕ) = i + 1 → μ j = μ i + k i) ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 → eU i j ^ (k i + 1) • v = 0 := by
  classical
  have h : ∀ i : Fin n, ∃ m : ℕ, ∀ j : Fin n, (j : ℕ) = i + 1 →
      μ j = μ i + m ∧ eU i j ^ (m + 1) • v = 0 := by
    intro i
    by_cases hi : (i : ℕ) + 1 < n
    · obtain ⟨m, hm⟩ := lowest_gap hv0 hlow hv (i := i) (j := ⟨i + 1, hi⟩) rfl
      refine ⟨m, fun j hj => ?_⟩
      have : j = ⟨i + 1, hi⟩ := Fin.ext hj
      subst this
      exact hm
    · exact ⟨0, fun j hj => by have := j.isLt; omega⟩
  choose k hk using h
  exact ⟨k, fun i j hij => (hk i j hij).1, fun i j hij => (hk i j hij).2⟩

/-- The relations `E_{i,i+1}^{k_i+1} v = 0` for a lowest weight vector of a finite-dimensional
module, with `k` given by the gaps of the weight. -/
theorem rel_of_gap [Module.Finite ℂ M] {μ : Fin n → ℂ} {k : Fin n → ℕ} {v : M} (hv0 : v ≠ 0)
    (hlow : ∀ p q : Fin n, q < p → eU p q • v = 0) (hv : IsWt μ v)
    (hgap : ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j = μ i + k i) :
    ∀ i j : Fin n, (j : ℕ) = i + 1 → eU i j ^ (k i + 1) • v = 0 := by
  intro i j hij
  obtain ⟨m, hm, hzero⟩ := lowest_gap hv0 hlow hv hij
  have hmk : m = k i := by
    have h := hm.symm.trans (hgap i j hij)
    have : (m : ℂ) = k i := by linear_combination h
    exact_mod_cast this
  rw [← hmk]
  exact hzero

/-- `hgtW` of a shifted weight. -/
theorem hgtW_add_root (χ : Fin n → ℂ) (p q : Fin n) :
    hgtW (χ + Pi.single p 1 - Pi.single q 1) = hgtW χ + (dZero n p - dZero n q) := by
  simp only [hgtW, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- **Existence of lowest weight vectors.** If generalized weight vectors of the
finite-dimensional module `M` are weight vectors, every nonzero submodule contains a nonzero
lowest weight vector. -/
theorem exists_lowest_of_ne_bot [Module.Finite ℂ M]
    (hss : ∀ (χ : Fin n → ℂ) (x : M), x ∈ jointSpace χ → IsWt χ x)
    (P : Submodule (VermaGL.glU n) M) (hP : P ≠ ⊥) :
    ∃ v ∈ P, v ≠ 0 ∧ (∃ μ : Fin n → ℂ, IsWt μ v) ∧ ∀ p q : Fin n, q < p → eU p q • v = 0 := by
  classical
  set P' : Submodule ℂ M := P.restrictScalars ℂ
  set S : Set (Fin n → ℂ) := {χ | P' ⊓ jointSpace (M := M) χ ≠ ⊥} with hS
  have hSfin : S.Finite := by
    refine (finite_wtSet (M := M)).subset fun χ hχ => ?_
    simp only [hS, Set.mem_ofPred_eq] at hχ ⊢
    intro h
    exact hχ (by rw [h, inf_bot_eq])
  have hst : ∀ p : Fin n, Set.MapsTo (wtEnd (M := M) p) P' P' := fun p x hx => P.smul_mem _ hx
  have hSne : S.Nonempty := by
    let f : Fin n → Module.End ℂ P' := fun p => (wtEnd p).restrict (hst p)
    have hcomm : ∀ i j, Commute (f i) (f j) := by
      intro i j
      ext x
      change eU i i • (eU j j • (x : M)) = eU j j • (eU i i • (x : M))
      rw [← mul_smul, ← mul_smul, eU_diag_comm i j]
    have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
      (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
    obtain ⟨x0, hx0P, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    have hne : ∃ χ : Fin n → ℂ, (⨅ i, (f i).maxGenEigenspace (χ i)) ≠ ⊥ := by
      by_contra hall
      push Not at hall
      have : (⊤ : Submodule ℂ P') = ⊥ := by rw [← htop]; simp [hall]
      have hx : (⟨x0, hx0P⟩ : P') = 0 := by
        rw [← Submodule.mem_bot ℂ, ← this]; trivial
      exact hx00 (congrArg Subtype.val hx)
    obtain ⟨χ, hχ⟩ := hne
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
    have hyM : (y : M) ∈ P' ⊓ jointSpace χ := by
      have h := Submodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo (fun p => wtEnd (M := M) p)
        P' hst (μ := χ)
      change (y : M) ∈ P' ⊓ ⨅ p, (wtEnd (M := M) p).maxGenEigenspace (χ p)
      rw [h]
      exact Submodule.mem_map_of_mem hy
    refine ⟨χ, fun h => ?_⟩
    rw [h, Submodule.mem_bot] at hyM
    exact hy0 (Subtype.ext hyM)
  obtain ⟨χ, hχS, hmin⟩ := Set.exists_min_image S (fun χ => (hgtW χ).re) hSfin hSne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχS
  have hvP : v ∈ P := (Submodule.mem_inf.mp hv).1
  have hvw : IsWt χ v := hss χ v (Submodule.mem_inf.mp hv).2
  refine ⟨v, hvP, hv0, ⟨χ, hvw⟩, fun p q hqp => ?_⟩
  by_contra hne
  have hw' := hvw.eU_smul p q
  have hmem : χ + Pi.single p 1 - Pi.single q 1 ∈ S := by
    simp only [hS, Set.mem_ofPred_eq]
    intro h
    have : eU p q • v ∈ P' ⊓ jointSpace (χ + Pi.single p 1 - Pi.single q 1) :=
      Submodule.mem_inf.mpr ⟨P.smul_mem _ hvP, mem_jointSpace_of_isWt hw'⟩
    rw [h, Submodule.mem_bot] at this
    exact hne this
  have h1 := hmin _ hmem
  rw [hgtW_add_root, Complex.add_re] at h1
  have h2 : (dZero n p - dZero n q).re = (q : ℝ) - (p : ℝ) := by
    simp [dZero]
    ring
  rw [h2] at h1
  have h3 : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  linarith

/-! ## Maps out of `Q(ξ)` -/

section QuotLift

variable {ξ : Fin n → ℂ} {k : Fin n → ℕ}

/-- The module map `Q(ξ) → X`, `qgen ↦ x`, for a lowest weight vector `x` of weight `ξ` with
`E_{i,i+1}^{k_i+1} x = 0`. -/
def quotLift {X : Type*} [AddCommGroup X] [Module (VermaGL.glU n) X] [Module ℂ X]
    [IsScalarTower ℂ (VermaGL.glU n) X] (x : X) (hlow : ∀ p q : Fin n, q < p → eU p q • x = 0)
    (hdiag : IsWt ξ x)
    (hrel : ∀ i j : Fin n, (j : ℕ) = i + 1 → eU i j ^ (k i + 1) • x = 0) :
    VermaQuot ξ k →ₗ[VermaGL.glU n] X :=
  (singularSub ξ k).liftQ (vermaLift ξ x hlow hdiag) (by
    rw [singularSub, Submodule.span_le]
    rintro s ⟨i, j, hij, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [LinearMap.map_smul, show vermaLift ξ x hlow hdiag (VermaGL.gen n ξ) = x by
      simpa using vermaLift_smul_gen ξ x hlow hdiag 1]
    exact hrel i j hij)

variable {X : Type*} [AddCommGroup X] [Module (VermaGL.glU n) X] [Module ℂ X]
  [IsScalarTower ℂ (VermaGL.glU n) X] {x : X} (hlow : ∀ p q : Fin n, q < p → eU p q • x = 0)
  (hdiag : IsWt ξ x)
  (hrel : ∀ i j : Fin n, (j : ℕ) = i + 1 → eU i j ^ (k i + 1) • x = 0)

theorem quotLift_smul_qgen (u : VermaGL.glU n) :
    quotLift x hlow hdiag hrel (u • qgen ξ k) = u • x := by
  rw [LinearMap.map_smul, qgen, quotLift, Submodule.liftQ_apply]
  rw [show vermaLift ξ x hlow hdiag (VermaGL.gen n ξ) = x by
    simpa using vermaLift_smul_gen ξ x hlow hdiag 1]

theorem quotLift_qgen : quotLift x hlow hdiag hrel (qgen ξ k) = x := by
  simpa using quotLift_smul_qgen hlow hdiag hrel 1

theorem quotLift_injective (hgap : ∀ i j : Fin n, (j : ℕ) = i + 1 → ξ j = ξ i + k i)
    (hx0 : x ≠ 0) : Function.Injective (quotLift x hlow hdiag hrel) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have hmem := (isLowestCyclic_qgen ξ k hgap).mem_of_ne_bot _ hne
  rw [LinearMap.mem_ker, quotLift_qgen] at hmem
  exact hx0 hmem

end QuotLift

/-- **The generator of `Q(ξ)` is nonzero.** The singular part `Σ U s_i` is spanned by weight
vectors whose weights have larger height than `ξ`. -/
theorem qgen_ne_zero (ξ : Fin n → ℂ) (k : Fin n → ℕ)
    (hgap : ∀ i j : Fin n, (j : ℕ) = i + 1 → ξ j = ξ i + k i) : qgen ξ k ≠ 0 := by
  intro h
  rw [qgen, Submodule.Quotient.mk_eq_zero] at h
  have hspan := mem_singularSub_iff ξ k hgap h
  set Y : Set (Fin n → ℂ) := {χ | χ ≠ ξ} with hY
  have hle : Submodule.span ℂ {s | ∃ (i j : Fin n) (y : UniversalEnvelopingAlgebra ℂ (nUp n)),
      (j : ℕ) = i + 1 ∧ s = incUp n y • (eU i j ^ (k i + 1) • VermaGL.gen n ξ)} ≤
      ⨆ χ ∈ Y, jointSpace (M := VermaGL.LowerVerma n ξ) χ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, j, y, hij, rfl⟩
    set s := eU i j ^ (k i + 1) • VermaGL.gen n ξ
    have hlow := lower_smul_singular ξ k hgap hij
    have hwt := IsWt.pow_eU_smul (verma_diag ξ) i j (k i + 1)
    have hmem := lowest_smul_mem_span _ s hlow hwt (incUp n y)
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨β, rfl⟩
    have hw : IsWt (ξ + ((k i + 1 : ℕ) : ℂ) • (Pi.single i 1 - Pi.single j 1) + wtv β)
        (incUp n (monoUp n β) • s) := by
      rw [subInc_monoUp]; exact hwt.W_smul _
    have hχY : ξ + ((k i + 1 : ℕ) : ℂ) • (Pi.single i 1 - Pi.single j 1) + wtv β ∈ Y := by
      simp only [hY, Set.mem_ofPred_eq]
      intro heq
      have h1 := congrArg hgtW heq
      rw [hgtW_add, hgtW_add, hgtW_wtv] at h1
      have h2 : hgtW (((k i + 1 : ℕ) : ℂ) • (Pi.single i 1 - Pi.single j 1 : Fin n → ℂ)) =
          (k i : ℂ) + 1 := by
        simp only [hgtW, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, dZero]
        rw [hij]
        push_cast
        ring
      rw [h2] at h1
      have h3 : ((k i + 1 + hN β : ℕ) : ℂ) = 0 := by
        push_cast
        linear_combination h1
      have h4 : k i + 1 + hN β = 0 := by exact_mod_cast h3
      omega
    exact (le_biSup (fun χ => jointSpace (M := VermaGL.LowerVerma n ξ) χ) hχY)
      (mem_jointSpace_of_isWt hw)
  have hgen : VermaGL.gen n ξ ∈ jointSpace (M := VermaGL.LowerVerma n ξ) ξ :=
    mem_jointSpace_of_isWt (verma_diag ξ)
  have hξY : ξ ∉ Y := by simp [hY]
  have := (Submodule.disjoint_def.mp (iSupIndep_jointSpace.disjoint_biSup hξY)) _ hgen
    (hle hspan)
  exact gen_ne_zero n ξ this

/-- **A lowest weight vector gives a highest weight vector of the reversed weight.** -/
theorem exists_highest_of_lowest [Module.Finite ℂ M] {ξ : Fin n → ℂ} {w : M} (hw0 : w ≠ 0)
    (hlow : ∀ p q : Fin n, q < p → eU p q • w = 0) (hw : IsWt ξ w) :
    ∃ b : M, b ≠ 0 ∧ IsWt (ξ ∘ Fin.revPerm) b ∧ ∀ p q : Fin n, p < q → eU p q • b = 0 := by
  classical
  obtain ⟨k, hgap, hrel⟩ := exists_lowest_data hw0 hlow hw
  set j := quotLift w hlow hw hrel with hj
  have hjinj := quotLift_injective hlow hw hrel hgap hw0
  have hg := isLowestCyclic_qgen ξ k hgap
  have hq0 : qgen ξ k ≠ 0 := qgen_ne_zero ξ k hgap
  obtain ⟨v', hv'0, hv'⟩ := exists_isWt_perm
    (fun i j hij => ⟨hg.raise_nil hij, hg.lower_nil hij⟩) Fin.revPerm ξ _ hq0 hg.isWt hg.intDiff
  obtain ⟨β', hβ', -⟩ := hg.exists_of_isWt hv'0 hv'
  have hD : (hN β' : ℂ) = -((n : ℂ) - 1) * ∑ p, ξ p - 2 * hgtW ξ := by
    rw [← hgtW_wtv]
    have e1 : hgtW (wtv β') = hgtW (ξ ∘ Fin.revPerm) - hgtW ξ := by
      rw [hβ', hgtW_add]; ring
    rw [e1, hgtW_comp_rev]
    ring
  have hup : ∀ p q : Fin n, p < q → eU p q • v' = 0 := by
    intro p q hpq
    by_contra hne
    have hw' := hv'.eU_smul p q
    obtain ⟨β'', hβ'', hvec⟩ := hg.exists_of_isWt hne hw'
    obtain ⟨γ, hγ⟩ := hg.partner β'' hvec
    have h1 : (hN β'' : ℂ) = hN β' + (dZero n p - dZero n q) := by
      rw [← hgtW_wtv, ← hgtW_wtv]
      have : wtv β'' = wtv β' + Pi.single p 1 - Pi.single q 1 := by
        funext a
        have h := congrFun hβ'' a
        have h' := congrFun hβ' a
        simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at h h' ⊢
        linear_combination -h + h'
      rw [this, hgtW_add_root]
    have h2 : (dZero n p - dZero n q) = (((q : ℕ) - (p : ℕ) : ℕ) : ℂ) := by
      have : (p : ℕ) < q := hpq
      rw [Nat.cast_sub this.le]
      simp only [dZero]
      ring
    rw [h2] at h1
    have h3 : ((hN β'' + hN γ : ℕ) : ℂ) = ((hN β' : ℕ) : ℂ) := by
      push_cast
      rw [hγ, hD]
    have h4 : hN β'' + hN γ = hN β' := by exact_mod_cast h3
    have h5 : hN β'' = hN β' + ((q : ℕ) - (p : ℕ)) := by exact_mod_cast h1
    have : (p : ℕ) < q := hpq
    omega
  refine ⟨j v', fun h => hv'0 (hjinj (by rw [h, map_zero])), fun p => ?_, fun p q hpq => ?_⟩
  · rw [← LinearMap.map_smul, hv' p, LinearMap.map_smul_of_tower]
  · rw [← LinearMap.map_smul, hup p q hpq, map_zero]

end Langlands.Archimedean.GLPRV
