import Langlands.Representation.Archimedean.SpecialLinearUnitaryTrickStatement
import Langlands.Representation.Archimedean.SpecialLinearLeadingMinors
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight
import Langlands.Representation.Archimedean.InvariantInnerProductQuotient

/-!
# Proof of Weyl's unitary trick for `𝔰𝔩_n(ℂ)`

Let `σ` be an irreducible finite-dimensional representation of `𝔰𝔩_n(ℂ)` on `F`, with highest
weight vector `v` and highest weight given by natural numbers `a_m`. The polynomial ring
`ℂ[x_{jk}]`, on which `X` acts by the derivation `D_X`, contains the highest weight vector
`w_a = ∏_m Δ_{m+1}^{a_m}` of the same weight, and its Fischer inner product makes every
`X ∈ 𝔰𝔲(n)` skew-Hermitian. Let `N ⊆ F × ℂ[x_{jk}]` be the smallest subspace containing
`(v, w_a)` and stable under the lowering operators `E_ij` (`j < i`). Then:

* `N` is stable under all of `𝔰𝔩_n(ℂ)`;
* `N` lies in `ℂ (v, w_a)` plus the eigenspaces of the grading element `H₀` whose eigenvalues
  have smaller real part, so `(v, 0) ∉ N`; by irreducibility `(u, 0) ∈ N` forces `u = 0`, and
  the first projection maps `N` onto `F`;
* `N` is finite-dimensional, and the Fischer inner product of the second components is an inner
  product on `N` for which `𝔰𝔲(n)` acts by skew-Hermitian operators.

Transporting this inner product along the first projection `N → F` proves
`SpecialLinearUnitaryTrickStatement`.
-/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

open LieAlgebra.SpecialLinear (sl)
open SpecialLinearFischer SpecialLinearWeights

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SpecialLinearUnitaryTrick

variable {n : ℕ}

theorem Eoff_self (i : Fin n) : Eoff i i = 0 := by
  simp [Eoff]

/-! ### The representation on `F × ℂ[x_{jk}]` -/

section Tau

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- The representation `X ↦ σ(X) ⊕ D_X` of `𝔰𝔩_n(ℂ)` on `F × ℂ[x_{jk}]`. -/
def tau (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) :
    sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (F × Poly n) where
  toFun X := (σ X).prodMap (der (X : Matrix (Fin n) (Fin n) ℂ)).toLinearMap
  map_add' X Y := by
    apply LinearMap.ext
    intro y
    apply Prod.ext
    · simp only [LinearMap.prodMap_apply, map_add, LinearMap.add_apply, Prod.fst_add]
    · simp only [LinearMap.prodMap_apply, LinearMap.add_apply, Prod.snd_add, coe_add, der_add,
        Derivation.coeFn_coe, Derivation.add_apply]
  map_smul' r X := by
    apply LinearMap.ext
    intro y
    apply Prod.ext
    · simp only [LinearMap.prodMap_apply, map_smul, LinearMap.smul_apply, Prod.smul_fst,
        RingHom.id_apply]
    · simp only [LinearMap.prodMap_apply, LinearMap.smul_apply, Prod.smul_snd, coe_smul,
        der_smul, Derivation.coeFn_coe, Derivation.smul_apply, RingHom.id_apply]
  map_lie' {X Y} := by
    rw [LieRing.of_associative_ring_bracket]
    apply LinearMap.ext
    intro y
    apply Prod.ext
    · simp only [LinearMap.prodMap_apply, LinearMap.sub_apply, Module.End.mul_apply,
        Prod.fst_sub]
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply]
    · simp only [LinearMap.prodMap_apply, LinearMap.sub_apply, Module.End.mul_apply,
        Prod.snd_sub, Derivation.coeFn_coe]
      rw [LieAlgebra.SpecialLinear.sl_bracket, der_commutator, Derivation.commutator_apply]

theorem tau_apply (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) (X : sl (Fin n) ℂ) (y : F × Poly n) :
    tau σ X y = (σ X y.1, der (X : Matrix (Fin n) (Fin n) ℂ) y.2) :=
  rfl

/-- `(v, w_a)` is killed by the raising operators when `v` is. -/
theorem tau_up (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) {v : F} (a : Fin n → ℕ)
    (hv : ∀ i j : Fin n, i < j → σ (Eoff i j) v = 0) (i j : Fin n) (hij : i < j) :
    tau σ (Eoff i j) (v, hwPoly a) = 0 := by
  rw [tau_apply, hv i j hij, val_Eoff, ite_eq_right hij.ne, der_single_hwPoly_of_lt hij]
  rfl

/-- `E_cc - E_00` acts on `(v, w_a)` by `b_c - b_0` when it does so on `v`. -/
theorem tau_diag (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) {v : F} (a : Fin n → ℕ)
    (hv : ∀ c : Fin n, σ (Ed c) v = (wsum a c - wsum a (zeroIdx c)) • v) (c : Fin n) :
    tau σ (Ed c) (v, hwPoly a) = (wsum a c - wsum a (zeroIdx c)) • (v, hwPoly a) := by
  rw [tau_apply, hv c, val_Ed, der_sub, Derivation.sub_apply, der_single_self_hwPoly,
    der_single_self_hwPoly, ← sub_smul, Prod.smul_mk]
  rfl

end Tau

/-! ### The lowering span of a highest weight vector -/

section Lowering

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The smallest subspace containing `x` and stable under the lowering operators `E_ij`,
`j < i`. -/
def lowerSpan (x : V) : Submodule ℂ V :=
  sInf {P | x ∈ P ∧ ∀ i j : Fin n, j < i → ∀ y ∈ P, ρ (Eoff i j) y ∈ P}

theorem mem_lowerSpan_self (x : V) : x ∈ lowerSpan ρ x :=
  Submodule.mem_sInf.mpr fun _ hP => hP.1

theorem lowerSpan_lower (x : V) {i j : Fin n} (hij : j < i) {y : V} (hy : y ∈ lowerSpan ρ x) :
    ρ (Eoff i j) y ∈ lowerSpan ρ x :=
  Submodule.mem_sInf.mpr fun P hP => hP.2 i j hij y (Submodule.mem_sInf.mp hy P hP)

theorem lowerSpan_le (x : V) {P : Submodule ℂ V} (hx : x ∈ P)
    (hP : ∀ i j : Fin n, j < i → ∀ y ∈ P, ρ (Eoff i j) y ∈ P) : lowerSpan ρ x ≤ P :=
  sInf_le ⟨hx, hP⟩

variable {ρ} {x : V} (hup : ∀ i j : Fin n, i < j → ρ (Eoff i j) x = 0) {κ : Fin n → ℂ}
  (hd : ∀ c : Fin n, ρ (Ed c) x = κ c • x)
include hup hd

/-- A trace-zero matrix that is upper triangular acts on the highest weight vector `x` by the
scalar `Σ_c X_cc κ_c`. -/
theorem apply_of_upper (X : sl (Fin n) ℂ)
    (hX : ∀ i j : Fin n, j < i → (X : Matrix (Fin n) (Fin n) ℂ) i j = 0) :
    ρ X x = (∑ c, (X : Matrix (Fin n) (Fin n) ℂ) c c * κ c) • x := by
  have hoff : ∀ i j : Fin n, ρ ((X : Matrix (Fin n) (Fin n) ℂ) i j • Eoff i j) x = 0 := by
    intro i j
    rw [map_smul, LinearMap.smul_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hup i j h, smul_zero]
    · rw [Eoff_self, map_zero, LinearMap.zero_apply, smul_zero]
    · rw [hX i j h, zero_smul]
  have e1 : ρ (∑ i, ∑ j, (X : Matrix (Fin n) (Fin n) ℂ) i j • Eoff i j) x = 0 := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hoff i j
  have e2 : ρ (∑ c, (X : Matrix (Fin n) (Fin n) ℂ) c c • Ed c) x =
      (∑ c, (X : Matrix (Fin n) (Fin n) ℂ) c c * κ c) • x := by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, LinearMap.smul_apply, hd, smul_smul]
  conv_lhs => rw [decomp X]
  rw [map_add, LinearMap.add_apply, e1, e2, zero_add]

/-- Every element of `𝔰𝔩_n(ℂ)` maps `x` into its lowering span. -/
theorem apply_mem_lowerSpan (X : sl (Fin n) ℂ) : ρ X x ∈ lowerSpan ρ x := by
  have hoff : ∀ i j : Fin n, ρ (Eoff i j) x ∈ lowerSpan ρ x := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hup i j h]
      exact zero_mem _
    · rw [Eoff_self, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · exact lowerSpan_lower ρ x h (mem_lowerSpan_self ρ x)
  rw [decomp X, map_add, LinearMap.add_apply]
  refine add_mem ?_ ?_
  · rw [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hoff i j)
  · rw [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul, LinearMap.smul_apply, hd, smul_smul]
    exact Submodule.smul_mem _ _ (mem_lowerSpan_self ρ x)

/-- The lowering span of a highest weight vector is stable under all of `𝔰𝔩_n(ℂ)`. -/
theorem lowerSpan_stable (X : sl (Fin n) ℂ) {y : V} (hy : y ∈ lowerSpan ρ x) :
    ρ X y ∈ lowerSpan ρ x := by
  set N := lowerSpan ρ x with hNdef
  let N'' : Submodule ℂ V := N ⊓ ⨅ Y : sl (Fin n) ℂ, N.comap (ρ Y)
  have hle : N ≤ N'' := by
    apply lowerSpan_le ρ x
    · refine Submodule.mem_inf.mpr ⟨mem_lowerSpan_self ρ x, ?_⟩
      rw [Submodule.mem_iInf]
      intro Y
      exact apply_mem_lowerSpan hup hd Y
    · intro i j hij z hz
      obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
      rw [Submodule.mem_iInf] at hz2
      refine Submodule.mem_inf.mpr ⟨lowerSpan_lower ρ x hij hz1, ?_⟩
      rw [Submodule.mem_iInf]
      intro Y
      rw [Submodule.mem_comap]
      have h := LinearMap.congr_fun (map_lie_eq ρ Y (Eoff i j)) z
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        sub_eq_iff_eq_add] at h
      rw [h]
      exact add_mem (hz2 _) (lowerSpan_lower ρ x hij (hz2 Y))
  exact (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp (hle hy)).2 X

omit hup hd in
/-- **Weights of the lowering span.** If `H₀ x = μ₀ x`, the lowering span of `x` lies in
`ℂ x` plus the sum of the eigenspaces of `H₀` for eigenvalues `c` with `Re c < Re μ₀`. -/
theorem lowerSpan_le_sup {μ₀ : ℂ} (hμ₀ : ρ (H0 n) x = μ₀ • x) :
    lowerSpan ρ x ≤ Submodule.span ℂ {x} ⊔
      ⨆ c ∈ {c : ℂ | c.re < μ₀.re}, (ρ (H0 n)).eigenspace c := by
  apply lowerSpan_le ρ x (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
  intro i j hij y hy
  set κ' : ℂ := 2 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)) with hκ'
  have hrel : ρ (H0 n) * ρ (Eoff i j) - ρ (Eoff i j) * ρ (H0 n) = κ' • ρ (Eoff i j) := by
    rw [map_lie_eq, lie_H0_Eoff, map_smul]
  have hre : κ'.re < 0 := by
    have : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast hij
    simp only [hκ', Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.sub_im,
      Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
    linarith
  set M := ⨆ c ∈ {c : ℂ | c.re < μ₀.re}, (ρ (H0 n)).eigenspace c with hMdef
  have hmem : ∀ c : ℂ, c.re ≤ μ₀.re → ∀ u : V, ρ (H0 n) u = c • u → ρ (Eoff i j) u ∈ M := by
    intro c hc u hu
    have hlt : (c + κ').re < μ₀.re := by
      rw [Complex.add_re]
      linarith
    exact Submodule.mem_iSup_of_mem (c + κ') (Submodule.mem_iSup_of_mem hlt
      (Module.End.mem_eigenspace_iff.mpr (eigen_shift hrel hu)))
  have hM : M ≤ M.comap (ρ (Eoff i j)) := by
    refine iSup₂_le fun c hc => ?_
    intro u hu
    exact hmem c (le_of_lt hc) u (Module.End.mem_eigenspace_iff.mp hu)
  obtain ⟨y1, hy1, m, hm, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy1
  rw [map_add, map_smul]
  refine Submodule.mem_sup_right (add_mem (Submodule.smul_mem _ _ ?_) (hM hm))
  exact hmem μ₀ le_rfl x hμ₀

end Lowering

end SpecialLinearUnitaryTrick

open SpecialLinearUnitaryTrick in
/-- **Weyl's unitary trick for `𝔰𝔩_n(ℂ)`.** Every irreducible finite-dimensional representation
of `𝔰𝔩_n(ℂ)` has an inner product for which `𝔰𝔲(n)` acts by skew-Hermitian operators. -/
theorem specialLinearUnitaryTrick : SpecialLinearUnitaryTrickStatement := by
  intro n F _ _ _ σ hσ
  obtain ⟨hnt, hirr⟩ := hσ
  obtain ⟨v, hv0, hup, a, hd⟩ := exists_highestWeight σ
  set ρ := tau σ with hρ
  set x : F × Poly n := (v, hwPoly a) with hx
  set κ : Fin n → ℂ := fun c => wsum a c - wsum a (zeroIdx c) with hκ
  have hxup : ∀ i j : Fin n, i < j → ρ (Eoff i j) x = 0 := tau_up σ a hup
  have hxd : ∀ c : Fin n, ρ (Ed c) x = κ c • x := tau_diag σ a hd
  set N := lowerSpan ρ x with hN
  have hstab : ∀ X : sl (Fin n) ℂ, ∀ y ∈ N, ρ X y ∈ N := fun X y hy =>
    lowerSpan_stable hxup hxd X hy
  -- the weight of `x` for the grading element
  set μ₀ : ℂ := ∑ c, (H0 n : Matrix (Fin n) (Fin n) ℂ) c c * κ c with hμ₀def
  have hμ₀ : ρ (H0 n) x = μ₀ • x :=
    apply_of_upper hxup hxd (H0 n) fun i j h => Matrix.diagonal_apply_ne _ h.ne'
  have hle := lowerSpan_le_sup hμ₀
  -- `(u, 0) ∈ N` forces `u = 0`
  have hK : ∀ u : F, ((u, 0) : F × Poly n) ∈ N → u = 0 := by
    let K : Submodule ℂ F := N.comap (LinearMap.inl ℂ F (Poly n))
    have hKs : ∀ X : sl (Fin n) ℂ, ∀ u ∈ K, σ X u ∈ K := by
      intro X u hu
      have h := hstab X _ hu
      rw [hρ, tau_apply] at h
      simp only [LinearMap.inl_apply, map_zero] at h
      exact h
    rcases hirr K hKs with h | h
    · intro u hu
      have hu' : u ∈ K := hu
      rw [h] at hu'
      exact (Submodule.mem_bot ℂ).mp hu'
    · exfalso
      have hv : ((v, 0) : F × Poly n) ∈ N := by
        have hvK : v ∈ K := h ▸ Submodule.mem_top
        exact hvK
      obtain ⟨y1, hy1, m, hm, hsum⟩ := Submodule.mem_sup.mp (hle hv)
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy1
      have hσv : σ (H0 n) v = μ₀ • v := congrArg Prod.fst hμ₀
      have hv0' : ρ (H0 n) ((v, 0) : F × Poly n) = μ₀ • ((v, 0) : F × Poly n) := by
        rw [hρ, tau_apply, hσv, map_zero, Prod.smul_mk, smul_zero]
      have hmeig : m ∈ (ρ (H0 n)).eigenspace μ₀ := by
        have hm' : m = ((v, 0) : F × Poly n) - t • x := by
          rw [← hsum]
          abel
        rw [hm', Module.End.mem_eigenspace_iff, map_sub, map_smul, hμ₀, hv0', smul_sub,
          smul_comm μ₀ t x]
      have hdisj := (Module.End.eigenspaces_iSupIndep (ρ (H0 n))).disjoint_biSup
        (y := {c : ℂ | c.re < μ₀.re}) (x := μ₀) (by simp)
      have hm0 : m = 0 := (Submodule.disjoint_def.mp hdisj) m hmeig hm
      rw [hm0, add_zero] at hsum
      have h1 : t • v = v := congrArg Prod.fst hsum
      have h2 : t • hwPoly a = 0 := congrArg Prod.snd hsum
      rcases smul_eq_zero.mp h2 with ht | hw
      · rw [ht, zero_smul] at h1
        exact hv0 h1.symm
      · exact hwPoly_ne_zero a hw
  -- the first projection maps `N` onto `F`
  have hsurj : Function.Surjective ((LinearMap.fst ℂ F (Poly n)).comp N.subtype) := by
    let P : Submodule ℂ F := N.map (LinearMap.fst ℂ F (Poly n))
    have hPs : ∀ X : sl (Fin n) ℂ, ∀ u ∈ P, σ X u ∈ P := by
      intro X u hu
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hu
      exact Submodule.mem_map.mpr ⟨ρ X y, hstab X y hy, rfl⟩
    have hvP : v ∈ P := Submodule.mem_map.mpr ⟨x, mem_lowerSpan_self ρ x, rfl⟩
    rcases hirr P hPs with h | h
    · exact absurd ((Submodule.mem_bot ℂ).mp (h ▸ hvP)) hv0
    · intro u
      have hu : u ∈ P := h ▸ Submodule.mem_top
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hu
      exact ⟨⟨y, hy⟩, rfl⟩
  -- `N` is finite-dimensional: its second projection is injective into a homogeneous component
  set H := MvPolynomial.homogeneousSubmodule (Fin n × Fin n) ℂ (∑ m : Fin n, (m.val + 1) * a m)
    with hH
  have hNH : ∀ y ∈ N, y.2 ∈ H := by
    have hle' : N ≤ H.comap (LinearMap.snd ℂ F (Poly n)) := by
      apply lowerSpan_le ρ x
      · exact hwPoly_isHomogeneous a
      · intro i j _ y hy
        exact der_isHomogeneous _ hy
    exact fun y hy => hle' hy
  have hHfin : FiniteDimensional ℂ H :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n × Fin n) ℂ _)
  have hNfin : FiniteDimensional ℂ N := by
    let g : N →ₗ[ℂ] H :=
      ((LinearMap.snd ℂ F (Poly n)).comp N.subtype).codRestrict H fun y => hNH y y.2
    refine FiniteDimensional.of_injective g ?_
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy2 : (y : F × Poly n).2 = 0 := congrArg Subtype.val hy
    have hy' : (((y : F × Poly n).1, 0) : F × Poly n) ∈ N := by
      rw [← hy2]
      exact y.2
    have hy1 := hK _ hy'
    exact Subtype.ext (Prod.ext hy1 hy2)
  -- the Fischer inner product on `N`
  let c : InnerProductSpace.Core ℂ N :=
    { inner := fun y z => fischer (y : F × Poly n).2 (z : F × Poly n).2
      conj_inner_symm := fun y z => by
        rw [starRingEnd_apply]
        exact star_fischer _ _
      re_inner_nonneg := fun y => by
        rw [RCLike.re_to_complex, fischer_self, Complex.ofReal_re]
        exact fischer_self_nonneg _
      add_left := fun y y' z => fischer_add_left _ _ _
      smul_left := fun y z r => by
        rw [starRingEnd_apply]
        exact fischer_smul_left _ _ _
      definite := fun y hy => by
        have hy2 : (y : F × Poly n).2 = 0 := eq_zero_of_fischer_self _ hy
        have hy' : (((y : F × Poly n).1, 0) : F × Poly n) ∈ N := by
          rw [← hy2]
          exact y.2
        exact Subtype.ext (Prod.ext (hK _ hy') hy2) }
  -- transport along the first projection
  obtain ⟨h, hh⟩ := InvariantInnerProduct.exists_core_of_surjective c
    ((LinearMap.fst ℂ F (Poly n)).comp N.subtype) hsurj
    (ι := {X : sl (Fin n) ℂ // (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ)})
    (fun X => (ρ X.1).restrict (hstab X.1)) (fun X => σ X.1) (fun _ _ => rfl)
    (fun X y z => fischer_der_skew _ X.2 _ _)
  exact ⟨h, fun X hX u w => hh ⟨X, hX⟩ u w⟩

end Langlands.Archimedean
