import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakProjectionTailContinuity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RightFiniteUniqueness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.ExponentDirectSum

/-! # Weak parts of right-finite functions following a linear recurrence along a ray

For `j : A →* M`, restriction to a coset `x j(A)` commutes with the weak and positive parts of
`RationalOrbitPositiveConstantTerm` (`weakPart_restrictAlong`). For `A = ℤ`, an annihilating
polynomial of a function splits into annihilators of its weak and positive parts
(`aeval_weakPart_positivePart_eq_zero`). Consider a family of right-finite functions whose
values along a ray are, from a point on that may depend on the parameter, matrix coefficients
`ℓ(Tⁿ v)` of endomorphisms `T` of bounded dimension, with eigenvalues of modulus `1` or at most
`θ < 1`. If each of these matrix coefficients beyond a common index is continuous in the
parameter, then the weak part at the base point of the ray is continuous in the parameter
(`continuous_weakPart_of_compression`, `WeakPartCompressionContinuityStatement`).
-/

noncomputable section

open Polynomial Langlands.HarmonicAnalysis

namespace Langlands.HarishChandraSchwartz

section Commute

/-- An element commuting with `y` commutes with every polynomial in `y`. -/
theorem commute_aeval_of_commute {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    {x y : B} (h : Commute x y) (p : R[X]) : Commute x (aeval y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n r =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right r x).mul_right (h.pow_right n)

end Commute

section Spaces

variable {M : Type*} [Group M] {A : Type*} [CommGroup A] (j : A →* M)

/-- An endomorphism of `M → ℂ` commuting with all right translations by `j(A)` maps every span
of joint generalized eigenspaces of these translations into itself. -/
theorem mem_biSup_jointGenEigenspace_of_commute {L : Module.End ℂ (M → ℂ)}
    (hL : ∀ a, Commute (componentRightTranslation j a) L) (S : Set (A → ℂ)) {ψ : M → ℂ}
    (hψ : ψ ∈ ⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ) :
    L ψ ∈ ⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ := by
  have hle : (⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ) ≤
      (⨆ χ ∈ S, jointGenEigenspace (componentRightTranslation j) χ).comap L :=
    iSup₂_le fun χ hχ ψ' hψ' =>
      (le_iSup₂ (f := fun χ (_ : χ ∈ S) => jointGenEigenspace (componentRightTranslation j) χ)
        χ hχ) (mapsTo_jointGenEigenspace_of_commute _ hL χ hψ')
  exact hle hψ

/-- Polynomials in a right translation by `j(a)` commute with all right translations by
`j(A)`. -/
theorem commute_componentRightTranslation_aeval (a b : A) (p : ℂ[X]) :
    Commute (componentRightTranslation j b) (aeval (GroupAction.rightFunctions (j a)) p) := by
  refine commute_aeval_of_commute ?_ p
  change Commute (componentRightTranslation j b) (componentRightTranslation j a)
  exact commute_jointFamily _ b a

/-- The weak exponent space is stable under polynomials in a right translation by `j(a)`. -/
theorem aeval_mem_weakExponentSpace (a : A) (p : ℂ[X]) {ψ : M → ℂ}
    (hψ : ψ ∈ weakExponentSpace j) :
    aeval (GroupAction.rightFunctions (j a)) p ψ ∈ weakExponentSpace j :=
  mem_biSup_jointGenEigenspace_of_commute j
    (fun b => commute_componentRightTranslation_aeval j a b p) _ hψ

/-- The positive exponent space is stable under polynomials in a right translation by `j(a)`. -/
theorem aeval_mem_positiveExponentSpace (a : A) (p : ℂ[X]) {ψ : M → ℂ}
    (hψ : ψ ∈ positiveExponentSpace j) :
    aeval (GroupAction.rightFunctions (j a)) p ψ ∈ positiveExponentSpace j :=
  mem_biSup_jointGenEigenspace_of_commute j
    (fun b => commute_componentRightTranslation_aeval j a b p) _ hψ

end Spaces

section Cyclic

variable {M : Type*} [Group M] (j : Multiplicative ℤ →* M)

/-- An eigenfunction of the right translation by `j(1)` with eigenvalue `z ≠ 0` is a joint
eigenfunction of the right translations by `j(ℤ)`, with exponent `n ↦ zⁿ`. -/
theorem mem_jointGenEigenspace_of_eigen {z : ℂ} (hz : z ≠ 0) {y : M → ℂ}
    (hy : GroupAction.rightFunctions (j (Multiplicative.ofAdd 1)) y = z • y) :
    y ∈ jointGenEigenspace (componentRightTranslation j)
      (fun b => z ^ Multiplicative.toAdd b) := by
  have key : ∀ n : ℤ, componentRightTranslation j (Multiplicative.ofAdd n) y = z ^ n • y := by
    have h1 : componentRightTranslation j (Multiplicative.ofAdd 1) y = z • y := hy
    intro n
    induction n using Int.induction_on with
    | zero =>
      simp
    | succ n ih =>
      have e : Multiplicative.ofAdd ((n : ℤ) + 1) =
          Multiplicative.ofAdd (n : ℤ) * Multiplicative.ofAdd 1 := rfl
      rw [e, map_mul, Module.End.mul_apply, h1, map_smul, ih, smul_smul, zpow_add_one₀ hz,
        mul_comm]
    | pred n ih =>
      have e : Multiplicative.ofAdd (-(n : ℤ)) =
          Multiplicative.ofAdd (-(n : ℤ) - 1) * Multiplicative.ofAdd 1 := by
        rw [← ofAdd_add]; congr 1; ring
      have h2 := congrArg (componentRightTranslation j (Multiplicative.ofAdd (-(n : ℤ) - 1))) h1
      rw [← Module.End.mul_apply, ← map_mul, ← e, ih, map_smul] at h2
      have h3 : componentRightTranslation j (Multiplicative.ofAdd (-(n : ℤ) - 1)) y =
          z⁻¹ • (z ^ (-(n : ℤ)) • y) := by
        rw [h2, smul_smul, inv_mul_cancel₀ hz, one_smul]
      rw [h3, smul_smul, ← zpow_neg_one, ← zpow_add₀ hz]
      congr 2
      ring
  rw [mem_jointGenEigenspace]
  intro b
  refine ⟨1, ?_⟩
  have hb := key (Multiplicative.toAdd b)
  rw [ofAdd_toAdd] at hb
  rw [pow_one, LinearMap.sub_apply, hb, LinearMap.smul_apply, Module.End.one_apply, sub_self]

/-- An eigenfunction of the right translation by `j(1)` lies in the joint generalized
eigenspaces of all right translations by `j(ℤ)` for an exponent whose value at `1` is the
eigenvalue; it is zero for the eigenvalue `0`. -/
theorem eigen_mem_or_eq_zero {z : ℂ} {y : M → ℂ}
    (hy : GroupAction.rightFunctions (j (Multiplicative.ofAdd 1)) y = z • y) :
    y = 0 ∨ (z ≠ 0 ∧ y ∈ jointGenEigenspace (componentRightTranslation j)
      (fun b => z ^ Multiplicative.toAdd b)) := by
  by_cases hz : z = 0
  · left
    subst hz
    rw [zero_smul] at hy
    funext m
    have h := congrFun hy (m * (j (Multiplicative.ofAdd 1))⁻¹)
    simpa using h
  · exact Or.inr ⟨hz, mem_jointGenEigenspace_of_eigen j hz hy⟩

/-- An eigenfunction of the right translation by `j(1)` with eigenvalue of modulus `1` lies in
the weak exponent space. -/
theorem eigen_mem_weakExponentSpace {z : ℂ} (hz : ‖z‖ = 1) {y : M → ℂ}
    (hy : GroupAction.rightFunctions (j (Multiplicative.ofAdd 1)) y = z • y) :
    y ∈ weakExponentSpace j := by
  rcases eigen_mem_or_eq_zero j hy with h | ⟨hz0, h⟩
  · rw [h]; exact Submodule.zero_mem _
  · refine (le_iSup₂ (f := fun χ (_ : χ ∈ unitaryExponents (Multiplicative ℤ)) =>
      jointGenEigenspace (componentRightTranslation j) χ) _ ?_) h
    intro b
    rw [norm_zpow, hz, one_zpow]

/-- An eigenfunction of the right translation by `j(1)` with eigenvalue of modulus different
from `1` lies in the positive exponent space. -/
theorem eigen_mem_positiveExponentSpace {z : ℂ} (hz : ‖z‖ ≠ 1) {y : M → ℂ}
    (hy : GroupAction.rightFunctions (j (Multiplicative.ofAdd 1)) y = z • y) :
    y ∈ positiveExponentSpace j := by
  rcases eigen_mem_or_eq_zero j hy with h | ⟨hz0, h⟩
  · rw [h]; exact Submodule.zero_mem _
  · refine (le_iSup₂ (f := fun χ (_ : χ ∈ (unitaryExponents (Multiplicative ℤ))ᶜ) =>
      jointGenEigenspace (componentRightTranslation j) χ) _ ?_) h
    intro hU
    apply hz
    have h1 := hU (Multiplicative.ofAdd 1)
    simpa using h1

/-- Let `W₁` be stable under a linear map `S`, and let every eigenvector of `S` with an
eigenvalue in a multiset `s` lie in a space `W₂` with `W₁ ⊓ W₂ = 0`. Then `∏_{z ∈ s} (S - z)`
is injective on `W₁`. -/
theorem eq_zero_of_aeval_prod_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Module.End ℂ V) (W₁ W₂ : Submodule ℂ V) (hW : Disjoint W₁ W₂)
    (hS : ∀ p : ℂ[X], ∀ y ∈ W₁, aeval S p y ∈ W₁) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ∀ y : V, S y = z • y → y ∈ W₂) {y : V} (hy : y ∈ W₁)
    (h0 : aeval S (s.map fun z => X - C z).prod y = 0) : y = 0 := by
  induction s using Multiset.induction_on generalizing y with
  | empty => simpa using h0
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at h0
    set y' := aeval S (s.map fun z => X - C z).prod y
    have hy'1 : y' ∈ W₁ := hS _ y hy
    have heig : S y' = z • y' := by
      rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at h0
      exact h0
    have hy'2 : y' ∈ W₂ := hs z (Multiset.mem_cons_self z s) y' heig
    have hy'0 : y' = 0 := (Submodule.disjoint_def.mp hW) y' hy'1 hy'2
    exact ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) hy hy'0

open Classical in
/-- **Splitting an annihilator.** Let `φ` lie in the sum of the weak and positive exponent
spaces of `j(ℤ)` and be killed by `pw(S) pp(S)`, where `S` is the right translation by `j(1)`,
`pw = ∏_{z ∈ sw} (X - z)` has roots of modulus `1` and `pp = ∏_{z ∈ sp} (X - z)` has roots of
modulus different from `1`. Then `pw(S)` kills the weak part of `φ` and `pp(S)` its positive
part. -/
theorem aeval_weakPart_positivePart_eq_zero (sw sp : Multiset ℂ)
    (hsw : ∀ z ∈ sw, ‖z‖ = 1) (hsp : ∀ z ∈ sp, ‖z‖ ≠ 1) {φ : M → ℂ}
    (hφ : φ ∈ weakExponentSpace j ⊔ positiveExponentSpace j)
    (h0 : aeval (GroupAction.rightFunctions (j (Multiplicative.ofAdd 1)))
      ((sw.map fun z => X - C z).prod * (sp.map fun z => X - C z).prod) φ = 0) :
    aeval (GroupAction.rightFunctions (j (Multiplicative.ofAdd 1)))
        (sw.map fun z => X - C z).prod (weakPart j φ) = 0 ∧
      aeval (GroupAction.rightFunctions (j (Multiplicative.ofAdd 1)))
        (sp.map fun z => X - C z).prod (positivePart j φ) = 0 := by
  set S := GroupAction.rightFunctions (j (Multiplicative.ofAdd 1))
  set pw := (sw.map fun z => X - C z).prod
  set pp := (sp.map fun z => X - C z).prod
  obtain ⟨hw, hp⟩ := weakPart_mem_and_positivePart_mem j hφ
  have hsum : weakPart j φ + positivePart j φ = φ := weakPart_add_positivePart j φ
  have hdisj := disjoint_weakExponentSpace_positiveExponentSpace j
  -- `pw pp` kills both parts
  have hqw : aeval S (pw * pp) (weakPart j φ) = 0 := by
    have e : aeval S (pw * pp) (weakPart j φ) = -aeval S (pw * pp) (positivePart j φ) := by
      rw [eq_neg_iff_add_eq_zero, ← map_add, hsum, h0]
    have h1 : aeval S (pw * pp) (weakPart j φ) ∈ weakExponentSpace j :=
      aeval_mem_weakExponentSpace j _ _ hw
    have h2 : aeval S (pw * pp) (weakPart j φ) ∈ positiveExponentSpace j := by
      rw [e]
      exact Submodule.neg_mem _ (aeval_mem_positiveExponentSpace j _ _ hp)
    exact (Submodule.disjoint_def.mp hdisj) _ h1 h2
  have hqp : aeval S (pw * pp) (positivePart j φ) = 0 := by
    have e : aeval S (pw * pp) (positivePart j φ) = -aeval S (pw * pp) (weakPart j φ) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, hsum, h0]
    rw [e, hqw, neg_zero]
  constructor
  · -- `pp(S)` is injective on the weak space
    refine eq_zero_of_aeval_prod_eq_zero S (weakExponentSpace j) (positiveExponentSpace j) hdisj
      (fun p y hy => aeval_mem_weakExponentSpace j _ p hy) sp
      (fun z hz y hyz => eigen_mem_positiveExponentSpace j (hsp z hz) hyz)
      (aeval_mem_weakExponentSpace j _ _ hw) ?_
    rw [← Module.End.mul_apply, ← map_mul, mul_comm]
    exact hqw
  · -- `pw(S)` is injective on the positive space
    refine eq_zero_of_aeval_prod_eq_zero S (positiveExponentSpace j) (weakExponentSpace j)
      hdisj.symm (fun p y hy => aeval_mem_positiveExponentSpace j _ p hy) sw
      (fun z hz y hyz => eigen_mem_weakExponentSpace j (hsw z hz) hyz)
      (aeval_mem_positiveExponentSpace j _ _ hp) ?_
    rw [← Module.End.mul_apply, ← map_mul]
    exact hqp

end Cyclic

section Sequences

/-- Polynomials in the right translation by `a`, evaluated pointwise. -/
theorem aeval_rightFunctions_apply {M : Type*} [Group M] (a : M) (p : ℂ[X]) (φ : M → ℂ)
    (m : M) :
    aeval (GroupAction.rightFunctions a) p φ m =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * φ (m * a ^ i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← map_pow,
    GroupAction.rightFunctions_apply]

/-- A function on `ℤ` that is right finite and vanishes on a right half-line is zero. -/
theorem eq_zero_of_isRightFinite_of_tail {s : Multiplicative ℤ → ℂ}
    (hs : IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s) (N : ℤ)
    (h : ∀ n : ℤ, N ≤ n → s (Multiplicative.ofAdd n) = 0) : s = 0 := by
  obtain ⟨W, hW, hsW, hWst⟩ := hs
  refine eq_zero_of_eqOn_cone W (fun x ψ hψ => hWst x ⟨x, rfl⟩ ψ hψ)
    (S := {Multiplicative.ofAdd 1}) ?_ (C := {b | N ≤ Multiplicative.toAdd b})
    ⟨Multiplicative.ofAdd N, show N ≤ Multiplicative.toAdd (Multiplicative.ofAdd N) from le_rfl⟩
    ?_ hsW ?_
  · refine eq_top_iff.mpr fun b _ => ?_
    have hmem : Multiplicative.ofAdd (1 : ℤ) ∈
        Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) :=
      Subgroup.subset_closure (Set.mem_singleton _)
    have h2 := Subgroup.zpow_mem _ hmem (Multiplicative.toAdd b)
    have e : Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd b = b := by
      apply Multiplicative.toAdd.injective
      simp
    rwa [e] at h2
  · intro c hc s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    change N ≤ Multiplicative.toAdd c + 1
    have : N ≤ Multiplicative.toAdd c := hc
    omega
  · intro c hc
    rw [← ofAdd_toAdd c]
    exact h _ hc

/-- Polynomials in a right translation by an element of `H` preserve right finiteness for
`H`. -/
theorem isRightFinite_aeval {M : Type*} [Group M] {H : Subgroup M} {a : M} (ha : a ∈ H)
    (p : ℂ[X]) {φ : M → ℂ} (hφ : IsRightFinite H φ) :
    IsRightFinite H (aeval (GroupAction.rightFunctions a) p φ) := by
  obtain ⟨V, hV, hφV, hVst⟩ := hφ
  refine ⟨V, hV, ?_, hVst⟩
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [← map_pow]
  have e : GroupAction.rightFunctions (a ^ i) φ = fun m => φ (m * a ^ i) := by
    funext m
    rw [GroupAction.rightFunctions_apply]
  rw [e]
  exact hVst _ (H.pow_mem ha i) φ hφV

end Sequences

section Restriction

variable {M : Type*} [Group M] {A : Type*} [CommGroup A] (j : A →* M)

/-- Restriction of functions on `M` to the translate `x j(A)`, viewed as functions on `A`:
`f ↦ (a ↦ f (x j(a)))`. -/
def restrictAlong (x : M) : (M → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f a := f (x * j a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictAlong_apply (x : M) (f : M → ℂ) (a : A) :
    restrictAlong j x f a = f (x * j a) := rfl

/-- Restriction intertwines the right translations by `j(A)` on `M` with the right
translations of `A` on itself. -/
theorem restrictAlong_componentRightTranslation (x : M) (a : A) (f : M → ℂ) :
    restrictAlong j x (componentRightTranslation j a f) =
      componentRightTranslation (MonoidHom.id A) a (restrictAlong j x f) := by
  funext b
  simp [mul_assoc]

/-- Restriction maps the joint generalized eigenspaces of the right translations by `j(A)` to
the joint generalized eigenspaces of the right translations of `A`, with the same exponent. -/
theorem restrictAlong_mem_jointGenEigenspace (x : M) {χ : A → ℂ} {f : M → ℂ}
    (hf : f ∈ jointGenEigenspace (componentRightTranslation j) χ) :
    restrictAlong j x f ∈
      jointGenEigenspace (componentRightTranslation (MonoidHom.id A)) χ := by
  rw [mem_jointGenEigenspace] at hf ⊢
  intro a
  obtain ⟨k, hk⟩ := hf a
  refine ⟨k, ?_⟩
  have hc : (componentRightTranslation (MonoidHom.id A) a - χ a • 1).comp
      (restrictAlong j x) =
      (restrictAlong j x).comp (componentRightTranslation j a - χ a • 1) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, restrictAlong_componentRightTranslation]
  have h := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hc k) f
  simp only [LinearMap.comp_apply] at h
  rw [h, hk, map_zero]

/-- Restriction maps the weak exponent space of `j(A)` into that of `A`. -/
theorem restrictAlong_mem_weakExponentSpace (x : M) {f : M → ℂ}
    (hf : f ∈ weakExponentSpace j) :
    restrictAlong j x f ∈ weakExponentSpace (MonoidHom.id A) := by
  have hle : weakExponentSpace j ≤
      (weakExponentSpace (MonoidHom.id A)).comap (restrictAlong j x) :=
    iSup₂_le fun χ hχ _ hf' =>
      (le_iSup₂ (f := fun χ (_ : χ ∈ unitaryExponents A) =>
        jointGenEigenspace (componentRightTranslation (MonoidHom.id A)) χ) χ hχ)
        (restrictAlong_mem_jointGenEigenspace j x hf')
  exact hle hf

/-- Restriction maps the positive exponent space of `j(A)` into that of `A`. -/
theorem restrictAlong_mem_positiveExponentSpace (x : M) {f : M → ℂ}
    (hf : f ∈ positiveExponentSpace j) :
    restrictAlong j x f ∈ positiveExponentSpace (MonoidHom.id A) := by
  have hle : positiveExponentSpace j ≤
      (positiveExponentSpace (MonoidHom.id A)).comap (restrictAlong j x) :=
    iSup₂_le fun χ hχ _ hf' =>
      (le_iSup₂ (f := fun χ (_ : χ ∈ (unitaryExponents A)ᶜ) =>
        jointGenEigenspace (componentRightTranslation (MonoidHom.id A)) χ) χ hχ)
        (restrictAlong_mem_jointGenEigenspace j x hf')
  exact hle hf

/-- **The weak part commutes with restriction to `x j(A)`.** -/
theorem weakPart_restrictAlong (x : M) {f : M → ℂ}
    (hf : f ∈ weakExponentSpace j ⊔ positiveExponentSpace j) :
    weakPart (MonoidHom.id A) (restrictAlong j x f) = restrictAlong j x (weakPart j f) := by
  obtain ⟨hw, hp⟩ := weakPart_mem_and_positivePart_mem j hf
  refine weakPart_eq_of_mem _ (restrictAlong_mem_weakExponentSpace j x hw) ?_
  rw [← map_sub]
  exact restrictAlong_mem_positiveExponentSpace j x hp

/-- **The positive part commutes with restriction to `x j(A)`.** -/
theorem positivePart_restrictAlong (x : M) {f : M → ℂ}
    (hf : f ∈ weakExponentSpace j ⊔ positiveExponentSpace j) :
    positivePart (MonoidHom.id A) (restrictAlong j x f) =
      restrictAlong j x (positivePart j f) := by
  rw [positivePart, positivePart, weakPart_restrictAlong j x hf, map_sub]

/-- Restriction to `x j(A)` preserves right finiteness. -/
theorem isRightFinite_restrictAlong (x : M) {f : M → ℂ} (hf : IsRightFinite j.range f) :
    IsRightFinite (MonoidHom.id A).range (restrictAlong j x f) := by
  obtain ⟨V, hV, hfV, hVst⟩ := hf
  have := hV
  refine ⟨V.map (restrictAlong j x), inferInstance, Submodule.mem_map_of_mem hfV, ?_⟩
  rintro _ ⟨b, rfl⟩ _ ⟨φ, hφ, rfl⟩
  refine ⟨fun m => φ (m * j b), hVst (j b) ⟨b, rfl⟩ φ hφ, ?_⟩
  funext a
  simp [mul_assoc]

/-- Pointwise form of `weakPart_restrictAlong` for right-finite functions:
`f^w(x j(a))` is the weak part of `b ↦ f(x j(b))` at `a`. -/
theorem weakPart_mul_apply_of_isRightFinite (x : M) {f : M → ℂ}
    (hf : IsRightFinite j.range f) (a : A) :
    weakPart j f (x * j a) = weakPart (MonoidHom.id A) (fun b => f (x * j b)) a := by
  have h := weakPart_restrictAlong j x (mem_sup_of_isRightFinite j hf)
  exact (congrFun h a).symm

/-- Pointwise form of `positivePart_restrictAlong` for right-finite functions. -/
theorem positivePart_mul_apply_of_isRightFinite (x : M) {f : M → ℂ}
    (hf : IsRightFinite j.range f) (a : A) :
    positivePart j f (x * j a) =
      positivePart (MonoidHom.id A) (fun b => f (x * j b)) a := by
  have h := positivePart_restrictAlong j x (mem_sup_of_isRightFinite j hf)
  exact (congrFun h a).symm

/-- The weak part at `x` is the weak part at `1` of the restriction to `x j(A)`. -/
theorem weakPart_apply_of_isRightFinite (x : M) {f : M → ℂ}
    (hf : IsRightFinite j.range f) :
    weakPart j f x = weakPart (MonoidHom.id A) (fun b => f (x * j b)) 1 := by
  rw [← weakPart_mul_apply_of_isRightFinite j x hf 1, map_one, mul_one]

end Restriction

section Recurrence

variable {M : Type*} [Group M] (j : Multiplicative ℤ →* M)

private theorem ofAdd_mul_ofAdd_one_pow (n i : ℕ) :
    Multiplicative.ofAdd (n : ℤ) * Multiplicative.ofAdd (1 : ℤ) ^ i =
      Multiplicative.ofAdd ((n + i : ℕ) : ℤ) := by
  apply Multiplicative.toAdd.injective
  simp

/-- A monic complex polynomial of degree at most `d` whose roots have modulus `1` or at most `θ`
is the product of `∏_{z ∈ sw} (X - z)` and `∏_{z ∈ sp} (X - z)`, where the roots in `sw` have
modulus `1`, those in `sp` have modulus different from `1` and at most `θ`, and both multisets
have at most `d` elements. -/
private theorem exists_split_padding {θ : ℝ} (d : ℕ) {q : ℂ[X]}
    (hq : q.Monic) (hqd : q.natDegree ≤ d) (hroots : ∀ z ∈ q.roots, ‖z‖ = 1 ∨ ‖z‖ ≤ θ) :
    ∃ sw sp : Multiset ℂ, (∀ z ∈ sw, ‖z‖ = 1) ∧ (∀ z ∈ sp, ‖z‖ ≠ 1) ∧ (∀ z ∈ sp, ‖z‖ ≤ θ) ∧
      q = (sw.map fun z => X - C z).prod * (sp.map fun z => X - C z).prod ∧
      Multiset.card sw ≤ d ∧ Multiset.card sp ≤ d := by
  classical
  have hcard : Multiset.card q.roots = q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  refine ⟨q.roots.filter (fun z => ‖z‖ = 1), q.roots.filter (fun z => ¬ ‖z‖ = 1),
    fun z hz => (Multiset.mem_filter.mp hz).2, fun z hz => (Multiset.mem_filter.mp hz).2,
    fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hz, hz1⟩ := Multiset.mem_filter.mp hz
    exact (hroots z hz).resolve_left hz1
  · rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq hcard]
  · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (hcard.le.trans hqd)
  · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (hcard.le.trans hqd)

/-- **Continuity of the weak part from a linear recurrence along a ray.** Let `F ω` be a family
of functions on `M`, right finite for `j(ℤ)`, and `x ∈ M`. Suppose that for every `ω` the values
`F ω (x j(n))` satisfy, for `n ≥ N`, the linear recurrence of a monic polynomial `q ω` of
degree at most `d` whose roots have modulus `1` or at most `θ < 1`, and that each value
`ω ↦ F ω (x j(n))`, `n ≥ N`, is continuous. Then `ω ↦ (F ω)^w(x)`, the weak part along `j(ℤ)`
at `x`, is continuous. -/
theorem continuous_weakPart_of_recurrence {κ : Type*} [TopologicalSpace κ]
    (F : κ → M → ℂ) (hF : ∀ ω, IsRightFinite j.range (F ω)) (x : M) (d N : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (q : κ → ℂ[X]) (hq : ∀ ω, (q ω).Monic)
    (hqd : ∀ ω, (q ω).natDegree ≤ d) (hroots : ∀ ω, ∀ z ∈ (q ω).roots, ‖z‖ = 1 ∨ ‖z‖ ≤ θ)
    (hrec : ∀ ω, ∀ n : ℕ, N ≤ n →
      ∑ i ∈ Finset.range ((q ω).natDegree + 1),
        (q ω).coeff i * F ω (x * j (Multiplicative.ofAdd ((n + i : ℕ) : ℤ))) = 0)
    (hcont : ∀ n : ℕ, N ≤ n →
      Continuous fun ω => F ω (x * j (Multiplicative.ofAdd (n : ℤ)))) :
    Continuous fun ω => weakPart j (F ω) x := by
  classical
  let s : κ → Multiplicative ℤ → ℂ := fun ω => restrictAlong j x (F ω)
  have hs : ∀ ω, IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range (s ω) :=
    fun ω => isRightFinite_restrictAlong j x (hF ω)
  let S := GroupAction.rightFunctions
    ((MonoidHom.id (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ)))
  -- `q ω` annihilates the restricted sequence
  have hkill : ∀ ω, aeval S (q ω) (s ω) = 0 := by
    intro ω
    refine eq_zero_of_isRightFinite_of_tail
      (isRightFinite_aeval (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd 1, rfl⟩) _ (hs ω)) N fun n hn => ?_
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg N) hn)
    rw [aeval_rightFunctions_apply]
    have hm : N ≤ m := by exact_mod_cast hn
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hrec ω m hm)
    simp only [s, restrictAlong_apply, MonoidHom.id_apply, ofAdd_mul_ofAdd_one_pow]
  -- the split annihilators, padded to degree `d`
  have hsplit : ∀ ω, ∃ pw pp : ℂ[X], pw.Monic ∧ pp.Monic ∧ pw.natDegree = d ∧
      pp.natDegree = d ∧ (∀ z ∈ pw.roots, ‖z‖ = 1) ∧ (∀ z ∈ pp.roots, ‖z‖ ≤ θ) ∧
      aeval S pw (weakPart (MonoidHom.id _) (s ω)) = 0 ∧
      aeval S pp (positivePart (MonoidHom.id _) (s ω)) = 0 := by
    intro ω
    obtain ⟨sw, sp, hsw, hsp, hspθ, hqe, hcw, hcp⟩ :=
      exists_split_padding d (hq ω) (hqd ω) (hroots ω)
    have h0 := hkill ω
    rw [hqe] at h0
    obtain ⟨hw, hp⟩ := aeval_weakPart_positivePart_eq_zero (MonoidHom.id _) sw sp hsw hsp
      (mem_sup_of_isRightFinite _ (hs ω)) h0
    have hmw : (sw.map fun z => X - C z).prod.Monic :=
      monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
    have hmp : (sp.map fun z => X - C z).prod.Monic :=
      monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
    refine ⟨(sw.map fun z => X - C z).prod * (X - C 1) ^ (d - Multiset.card sw),
      (sp.map fun z => X - C z).prod * X ^ (d - Multiset.card sp),
      hmw.mul ((monic_X_sub_C 1).pow _), hmp.mul (monic_X_pow _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmw.natDegree_mul ((monic_X_sub_C 1).pow _), natDegree_multiset_prod_X_sub_C_eq_card,
        natDegree_pow, natDegree_X_sub_C, mul_one]
      omega
    · rw [hmp.natDegree_mul (monic_X_pow _), natDegree_multiset_prod_X_sub_C_eq_card,
        natDegree_X_pow]
      omega
    · intro z hz
      rw [roots_mul (hmw.mul ((monic_X_sub_C 1).pow _)).ne_zero, Multiset.mem_add,
        roots_multiset_prod_X_sub_C, roots_pow, roots_X_sub_C] at hz
      rcases hz with hz | hz
      · exact hsw z hz
      · rw [Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hz), norm_one]
    · intro z hz
      rw [roots_mul (hmp.mul (monic_X_pow _)).ne_zero, Multiset.mem_add,
        roots_multiset_prod_X_sub_C, roots_X_pow] at hz
      rcases hz with hz | hz
      · exact hspθ z hz
      · rw [Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hz), norm_zero]
        exact hθ₀
    · rw [mul_comm, map_mul, Module.End.mul_apply, hw, map_zero]
    · rw [mul_comm, map_mul, Module.End.mul_apply, hp, map_zero]
  choose pw pp hpw hpp hdw hdp hrw hrp haw hap using hsplit
  have hU : HasUniformSplitAnnihilators (MonoidHom.id (Multiplicative ℤ))
      (Multiplicative.ofAdd 1) s :=
    ⟨d, d, θ, pw, pp, hθ₀, hθ, hpw, hpp, hdw, hdp, hrw, hrp, haw, hap⟩
  have hc := hU.continuous_weakPart_of_tail 1 N fun n hn => by
    have e : ∀ ω, s ω (1 * (MonoidHom.id (Multiplicative ℤ)) (Multiplicative.ofAdd 1) ^ n) =
        F ω (x * j (Multiplicative.ofAdd (n : ℤ))) := by
      intro ω
      have h1 := ofAdd_mul_ofAdd_one_pow 0 n
      simp only [Nat.cast_zero, ofAdd_zero, one_mul, zero_add] at h1
      simp only [s, restrictAlong_apply, MonoidHom.id_apply, one_mul, h1]
    simp only [e]
    exact hcont n hn
  refine hc.congr fun ω => ?_
  rw [weakPart_apply_of_isRightFinite j x (hF ω)]
  rfl

/-- **A uniform threshold from a recurrence.** Let `s` be a right-finite function on `ℤ` and `g`
a sequence satisfying, for `n ≥ k`, the linear recurrence of a polynomial `q` with
`q(0) ≠ 0`. If `s(n) = g(n)` for all large `n`, then `s(n) = g(n)` for all `n ≥ k`. Indeed `q`
annihilates `s` (tail uniqueness), and `q(0) ≠ 0` lets the recurrence run backwards. -/
theorem eq_of_recurrence_of_eventuallyEq {s : Multiplicative ℤ → ℂ}
    (hs : IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s) {g : ℕ → ℂ} {q : ℂ[X]}
    (hq0 : q.coeff 0 ≠ 0) {k : ℕ}
    (hg : ∀ n : ℕ, k ≤ n → ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * g (n + i) = 0)
    {N : ℕ} (hsg : ∀ n : ℕ, N ≤ n → s (Multiplicative.ofAdd (n : ℤ)) = g n) :
    ∀ n : ℕ, k ≤ n → s (Multiplicative.ofAdd (n : ℤ)) = g n := by
  have hkill : aeval (GroupAction.rightFunctions (Multiplicative.ofAdd (1 : ℤ))) q s = 0 := by
    refine eq_zero_of_isRightFinite_of_tail
      (isRightFinite_aeval (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd 1, rfl⟩) _ hs)
      ((max N k : ℕ) : ℤ) fun n hn => ?_
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hn)
    have hm : max N k ≤ m := by exact_mod_cast hn
    rw [aeval_rightFunctions_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hg m (le_of_max_le_right hm))
    rw [ofAdd_mul_ofAdd_one_pow, hsg (m + i) (by omega)]
  have hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (q.natDegree + 1),
      q.coeff i * s (Multiplicative.ofAdd ((n + i : ℕ) : ℤ)) = 0 := by
    intro n
    have h := congrFun hkill (Multiplicative.ofAdd (n : ℤ))
    rw [aeval_rightFunctions_apply] at h
    simpa only [ofAdd_mul_ofAdd_one_pow, Pi.zero_apply] using h
  have key : ∀ t n : ℕ, k ≤ n → N ≤ n + t → s (Multiplicative.ofAdd (n : ℤ)) = g n := by
    intro t
    induction t with
    | zero => intro n _ hn; exact hsg n hn
    | succ t ih =>
      intro n hkn hn
      have hup : ∀ i ∈ Finset.range q.natDegree,
          q.coeff (i + 1) * s (Multiplicative.ofAdd ((n + (i + 1) : ℕ) : ℤ)) =
            q.coeff (i + 1) * g (n + (i + 1)) := by
        intro i _
        rw [ih (n + (i + 1)) (by omega) (by omega)]
      have h1 := hrec n
      have h2 := hg n hkn
      rw [Finset.sum_range_succ', Finset.sum_congr rfl hup] at h1
      rw [Finset.sum_range_succ'] at h2
      have h3 : q.coeff 0 * s (Multiplicative.ofAdd ((n + 0 : ℕ) : ℤ)) =
          q.coeff 0 * g (n + 0) := by
        linear_combination h1 - h2
      simpa using mul_left_cancel₀ hq0 h3
  exact fun n hkn => key (N - n) n hkn (by omega)

/-- **Continuity of the weak part from an eventual recurrence.** As
`continuous_weakPart_of_recurrence`, but the values `F ω (x j(n))` need only agree with a
sequence `g ω n` for `n` larger than a bound depending on `ω`. The sequence must satisfy the
recurrence of `q ω` for `n ≥ N`, with `q ω (0) ≠ 0`, and each `ω ↦ g ω n`, `n ≥ N`, must be
continuous. -/
theorem continuous_weakPart_of_eventual_recurrence {κ : Type*} [TopologicalSpace κ]
    (F : κ → M → ℂ) (hF : ∀ ω, IsRightFinite j.range (F ω)) (x : M) (d N : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (q : κ → ℂ[X]) (hq : ∀ ω, (q ω).Monic)
    (hq0 : ∀ ω, (q ω).coeff 0 ≠ 0) (hqd : ∀ ω, (q ω).natDegree ≤ d)
    (hroots : ∀ ω, ∀ z ∈ (q ω).roots, ‖z‖ = 1 ∨ ‖z‖ ≤ θ) (g : κ → ℕ → ℂ)
    (hrec : ∀ ω, ∀ n : ℕ, N ≤ n →
      ∑ i ∈ Finset.range ((q ω).natDegree + 1), (q ω).coeff i * g ω (n + i) = 0)
    (hFg : ∀ ω, ∃ Nω : ℕ, ∀ n : ℕ, Nω ≤ n →
      F ω (x * j (Multiplicative.ofAdd (n : ℤ))) = g ω n)
    (hcont : ∀ n : ℕ, N ≤ n → Continuous fun ω => g ω n) :
    Continuous fun ω => weakPart j (F ω) x := by
  have hFg' : ∀ ω, ∀ n : ℕ, N ≤ n → F ω (x * j (Multiplicative.ofAdd (n : ℤ))) = g ω n := by
    intro ω
    obtain ⟨Nω, hNω⟩ := hFg ω
    exact eq_of_recurrence_of_eventuallyEq (isRightFinite_restrictAlong j x (hF ω)) (hq0 ω)
      (hrec ω) (N := Nω) (fun n hn => by simpa using hNω n hn)
  refine continuous_weakPart_of_recurrence j F hF x d N hθ₀ hθ q hq hqd hroots
    (fun ω n hn => ?_) (fun n hn => ?_)
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hrec ω n hn)
    rw [hFg' ω (n + i) (by omega)]
  · exact (hcont n hn).congr fun ω => (hFg' ω n hn).symm

/-- If `(Tⁿ) (q(T) v) = 0`, then `n ↦ ℓ (Tⁿ v)` satisfies the recurrence of `q` at `n`. -/
theorem sum_coeff_mul_apply_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (q : ℂ[X]) (ℓ : V →ₗ[ℂ] ℂ) (v : V) (n : ℕ)
    (h : (T ^ n) (aeval T q v) = 0) :
    ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * ℓ ((T ^ (n + i)) v) = 0 := by
  have h2 : ℓ ((T ^ n) (aeval T q v)) = 0 := by rw [h, map_zero]
  rw [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, map_sum] at h2
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
  rw [LinearMap.smul_apply, map_smul, map_smul, pow_add, Module.End.mul_apply, smul_eq_mul]

/-- **The characteristic polynomial without its roots at `0`.** For an endomorphism `T` of a
finite-dimensional complex vector space `V` there is a monic `q` with `q(0) ≠ 0`, of degree at
most `dim V`, whose roots are eigenvalues of `T`, such that every matrix coefficient
`n ↦ ℓ (Tⁿ v)` satisfies the recurrence of `q` for `n ≥ dim V`. Here `q` is the product of the
`X - z` over the nonzero roots `z` of the characteristic polynomial `χ_T = q Xᵐ`, and
`Tⁿ q(T) = T^{n-m} χ_T(T) = 0` for `n ≥ m` by Cayley–Hamilton. -/
theorem exists_recurrence_of_finiteDimensional {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) :
    ∃ q : ℂ[X], q.Monic ∧ q.coeff 0 ≠ 0 ∧ q.natDegree ≤ Module.finrank ℂ V ∧
      (∀ z ∈ q.roots, T.HasEigenvalue z) ∧
      ∀ (ℓ : V →ₗ[ℂ] ℂ) (v : V) (n : ℕ), Module.finrank ℂ V ≤ n →
        ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * ℓ ((T ^ (n + i)) v) = 0 := by
  classical
  have hp : T.charpoly.Monic := LinearMap.charpoly_monic T
  have hcard : Multiset.card T.charpoly.roots = T.charpoly.natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hdeg : T.charpoly.natDegree = Module.finrank ℂ V := LinearMap.charpoly_natDegree T
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = T.charpoly.roots.filter (fun z => z ≠ 0) := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = T.charpoly.roots.filter (fun z => ¬ z ≠ 0) := ⟨_, rfl⟩
  have hq : (s₁.map fun z => X - C z).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have hrep : s₀ = Multiset.replicate (Multiset.card s₀) 0 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun z hz => by
      rw [hs₀] at hz
      exact not_not.mp (Multiset.mem_filter.mp hz).2⟩
  have hfac : T.charpoly = X ^ Multiset.card s₀ * (s₁.map fun z => X - C z).prod := by
    have e1 : T.charpoly = ((s₁ + s₀).map fun z => X - C z).prod := by
      rw [hs₁, hs₀, Multiset.filter_add_not,
        prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard]
    have e2 : (s₀.map fun z => X - C z).prod = X ^ Multiset.card s₀ := by
      conv_lhs => rw [hrep]
      rw [Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero]
    rw [e1, Multiset.map_add, Multiset.prod_add, e2, mul_comm]
  have hcard₁ : Multiset.card s₁ ≤ Module.finrank ℂ V := by
    rw [← hdeg, ← hcard, hs₁]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hcard₀ : Multiset.card s₀ ≤ Module.finrank ℂ V := by
    rw [← hdeg, ← hcard, hs₀]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hroots : (s₁.map fun z => X - C z).prod.roots = s₁ := roots_multiset_prod_X_sub_C s₁
  refine ⟨(s₁.map fun z => X - C z).prod, hq, ?_, ?_, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero]
    intro h0
    have hmem : (0 : ℂ) ∈ (s₁.map fun z => X - C z).prod.roots :=
      (mem_roots hq.ne_zero).mpr h0
    rw [hroots, hs₁] at hmem
    exact (Multiset.mem_filter.mp hmem).2 rfl
  · rw [natDegree_multiset_prod_X_sub_C_eq_card]
    exact hcard₁
  · intro z hz
    rw [hroots, hs₁] at hz
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr
      (isRoot_of_mem_roots (Multiset.mem_filter.mp hz).1)
  · intro ℓ v n hn
    refine sum_coeff_mul_apply_pow_eq_zero T _ ℓ v n ?_
    have hm : Multiset.card s₀ ≤ n := hcard₀.trans hn
    have e : T ^ Multiset.card s₀ = aeval T (X ^ Multiset.card s₀ : ℂ[X]) := by
      rw [map_pow, aeval_X]
    have hkill : (T ^ Multiset.card s₀) (aeval T (s₁.map fun z => X - C z).prod v) = 0 := by
      rw [← Module.End.mul_apply, e, ← map_mul, ← hfac, LinearMap.aeval_self_charpoly,
        LinearMap.zero_apply]
    rw [← Nat.sub_add_cancel hm, pow_add, Module.End.mul_apply, hkill, map_zero]

/-- **Continuity of the weak part from compressions along a ray.** Let `F ω` be a family of
functions on `M`, right finite for `j(ℤ)`, and `x ∈ M`. Suppose that for every `ω` there are a
complex vector space `V ω` of dimension at most `d`, an endomorphism `T ω` of `V ω` whose
eigenvalues have modulus `1` or at most `θ < 1`, a vector `v ω` and a linear form `ℓ ω` with
`F ω (x j(n)) = ℓ ω ((T ω)ⁿ (v ω))` for all `n` beyond a bound depending on `ω`. Suppose also
that each `ω ↦ ℓ ω ((T ω)ⁿ (v ω))`, `n ≥ N`, is continuous. Then `ω ↦ (F ω)^w(x)` is
continuous. -/
theorem continuous_weakPart_of_compression {κ : Type*} [TopologicalSpace κ]
    (F : κ → M → ℂ) (hF : ∀ ω, IsRightFinite j.range (F ω)) (x : M) (d N : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (V : κ → Type*) [∀ ω, AddCommGroup (V ω)]
    [∀ ω, Module ℂ (V ω)] [∀ ω, FiniteDimensional ℂ (V ω)]
    (hV : ∀ ω, Module.finrank ℂ (V ω) ≤ d) (T : ∀ ω, Module.End ℂ (V ω))
    (hT : ∀ ω μ, (T ω).HasEigenvalue μ → ‖μ‖ = 1 ∨ ‖μ‖ ≤ θ)
    (ℓ : ∀ ω, V ω →ₗ[ℂ] ℂ) (v : ∀ ω, V ω)
    (hFT : ∀ ω, ∃ Nω : ℕ, ∀ n : ℕ, Nω ≤ n →
      F ω (x * j (Multiplicative.ofAdd (n : ℤ))) = ℓ ω ((T ω ^ n) (v ω)))
    (hcont : ∀ n : ℕ, N ≤ n → Continuous fun ω => ℓ ω ((T ω ^ n) (v ω))) :
    Continuous fun ω => weakPart j (F ω) x := by
  choose q hq hq0 hqd hqroots hqrec using fun ω => exists_recurrence_of_finiteDimensional (T ω)
  exact continuous_weakPart_of_eventual_recurrence j F hF x d (max N d) hθ₀ hθ q hq hq0
    (fun ω => (hqd ω).trans (hV ω)) (fun ω z hz => hT ω z (hqroots ω z hz))
    (fun ω n => ℓ ω ((T ω ^ n) (v ω)))
    (fun ω n hn => hqrec ω (ℓ ω) (v ω) n ((hV ω).trans (le_of_max_le_right hn))) hFT
    (fun n hn => hcont n (le_of_max_le_left hn))

end Recurrence

section Statement

universe u₁ u₂ u₃

/-- **Continuity of the weak part from compressions along a ray**, as a proposition. For a
family `F ω` of functions on a group `M`, right finite for the image of `j : ℤ → M`, and a
point `x ∈ M`: suppose that for every `ω` the values `F ω (x j(n))` are, for all `n` beyond a
bound depending on `ω`, the matrix coefficients `ℓ_ω(T_ωⁿ v_ω)` of an endomorphism `T_ω` of a
complex vector space of dimension at most `d`, whose eigenvalues have modulus `1` or at most
`θ < 1`. Suppose also that each `ω ↦ ℓ_ω(T_ωⁿ v_ω)`, `n ≥ N`, is continuous. Then
`ω ↦ (F ω)^w(x)`, the weak part along `j(ℤ)` at `x`, is continuous. -/
def WeakPartCompressionContinuityStatement : Prop :=
  ∀ (κ : Type u₁) [TopologicalSpace κ] (M : Type u₂) [Group M] (j : Multiplicative ℤ →* M)
    (F : κ → M → ℂ), (∀ ω, IsRightFinite j.range (F ω)) →
    ∀ (x : M) (d N : ℕ) (θ : ℝ), 0 ≤ θ → θ < 1 →
    ∀ (V : κ → Type u₃) [∀ ω, AddCommGroup (V ω)] [∀ ω, Module ℂ (V ω)]
      [∀ ω, FiniteDimensional ℂ (V ω)], (∀ ω, Module.finrank ℂ (V ω) ≤ d) →
    ∀ T : ∀ ω, Module.End ℂ (V ω), (∀ ω μ, (T ω).HasEigenvalue μ → ‖μ‖ = 1 ∨ ‖μ‖ ≤ θ) →
    ∀ (ℓ : ∀ ω, V ω →ₗ[ℂ] ℂ) (v : ∀ ω, V ω),
    (∀ ω, ∃ Nω : ℕ, ∀ n : ℕ, Nω ≤ n →
      F ω (x * j (Multiplicative.ofAdd (n : ℤ))) = ℓ ω ((T ω ^ n) (v ω))) →
    (∀ n : ℕ, N ≤ n → Continuous fun ω => ℓ ω ((T ω ^ n) (v ω))) →
    Continuous fun ω => weakPart j (F ω) x

/-- `WeakPartCompressionContinuityStatement` holds. -/
theorem weakPartCompressionContinuity :
    WeakPartCompressionContinuityStatement.{u₁, u₂, u₃} :=
  fun _ _ _ _ j F hF x d N _ hθ₀ hθ V _ _ _ hV T hT ℓ v hFT hcont =>
    continuous_weakPart_of_compression j F hF x d N hθ₀ hθ V hV T hT ℓ v hFT hcont

end Statement


end Langlands.HarishChandraSchwartz
