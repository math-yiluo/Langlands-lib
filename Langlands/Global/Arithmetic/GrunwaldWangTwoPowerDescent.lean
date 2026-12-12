import Langlands.BaseChange.Unitary.TotallyRealCyclicEtaleGlobalizationStatement
import Langlands.ClassFieldTheory.Global.UnramifiedCyclotomicProof
import Langlands.Global.Arithmetic.LocalPowerDescent
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.CMField

/-! # Two-power descent over totally real fields -/

noncomputable section

open Filter Polynomial
open scoped NumberField

namespace Langlands.Global.Arithmetic

open BaseChange.Unitary

private local instance (K : Type) [Field K] [NumberField K] (v : FinitePlace K) :
    CharZero (FiniteCompletion K v) :=
  charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K v)).injective

private theorem primitive_twoPower_of_le {E : Type*} [Field E] {s r : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ (2 ^ s)) (hr : r ≤ s) :
    IsPrimitiveRoot (ζ ^ (2 ^ (s - r))) (2 ^ r) :=
  hζ.pow (by positivity) (by rw [← pow_add, Nat.sub_add_cancel hr])

private theorem twoPower_eq_one_of_no_next_root {E : Type*} [Field E] {s t : ℕ} {x : E}
    (hnext : ¬ ∃ θ : E, IsPrimitiveRoot θ (2 ^ (s + 1))) (hx : x ^ (2 ^ t) = 1) :
    x ^ (2 ^ s) = 1 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    (orderOf_dvd_iff_pow_eq_one.2 hx)
  have hprim : IsPrimitiveRoot x (2 ^ j) := hj ▸ IsPrimitiveRoot.orderOf x
  have hle : j ≤ s := by
    by_contra h
    exact hnext ⟨_, primitive_twoPower_of_le hprim (by omega)⟩
  exact orderOf_dvd_iff_pow_eq_one.1 (hj ▸ pow_dvd_pow 2 hle)

private theorem exists_maximal_twoPower_root (E : Type*) [Field E] [NumberField E]
    (hi : ∃ ζ : E, IsPrimitiveRoot ζ (2 ^ 2)) :
    ∃ (s : ℕ) (ζ : E), 2 ≤ s ∧ IsPrimitiveRoot ζ (2 ^ s) ∧
      ¬ ∃ θ : E, IsPrimitiveRoot θ (2 ^ (s + 1)) := by
  classical
  let P (r : ℕ) := ∃ x : E, IsPrimitiveRoot x (2 ^ r)
  let N := NumberField.Units.torsionOrder E
  have hbound {r : ℕ} (h : P r) : r ≤ N := by
    obtain ⟨x, hx⟩ := h
    let : NeZero (2 ^ r) := ⟨by positivity⟩
    exact r.lt_two_pow_self.le.trans (Nat.le_of_dvd
      (NumberField.Units.torsionOrder_pos E) (NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hx))
  let s := Nat.findGreatest P N
  obtain ⟨ζ, hζ⟩ := Nat.findGreatest_spec (P := P) (hbound hi) hi
  refine ⟨s, ζ, Nat.le_findGreatest (hbound hi) hi, hζ, ?_⟩
  exact fun h => Nat.findGreatest_is_greatest (Nat.lt_succ_self s) (hbound h) h

private theorem complex_conj_of_pow_eq_one {ζ : ℂ} {n : ℕ} [NeZero n] (h : ζ ^ n = 1) :
    star ζ = ζ⁻¹ := by
  lift ζ to ℂˣ using IsUnit.of_pow_eq_one h (NeZero.ne _)
  simpa using Complex.conj_rootsOfUnity ((mem_rootsOfUnity' n ζ).2 h)

private theorem totallyReal_no_primitive_four (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] : ¬ ∃ ζ : K, IsPrimitiveRoot ζ 4 := by
  rintro ⟨ζ, hζ⟩
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hreal := NumberField.ComplexEmbedding.isReal_iff.1
    (NumberField.IsTotallyReal.complexEmbedding_isReal φ)
  have hζ' := hζ.map_of_injective φ.injective
  have hfix : star (φ ζ) = φ ζ := DFunLike.congr_fun hreal ζ
  have hsq : φ ζ ^ 2 = 1 := by
    have h := complex_conj_of_pow_eq_one hζ'.pow_eq_one
    rw [hfix] at h
    rw [pow_two]
    exact (congrArg (· * φ ζ) h).trans (inv_mul_cancel₀ (hζ'.ne_zero four_ne_zero))
  exact (by decide : ¬ 4 ∣ 2) (hζ'.dvd_of_pow_eq_one 2 hsq)

private theorem finrank_cyclotomic_four_le (F : Type*) [Field F] [CharZero F] :
    Module.finrank F (CyclotomicField 4 F) ≤ 2 :=
  Nat.le_of_dvd Nat.zero_lt_two (by
    have h := CyclotomicPrimePowerGalois.finrank_dvd_totient
      (K := F) (L := CyclotomicField 4 F) (m := 4)
    rw [show Nat.totient 4 = 2 by decide] at h
    exact h)

private theorem finrank_cyclotomic_four (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    Module.finrank K (CyclotomicField 4 K) = 2 := by
  have hle := finrank_cyclotomic_four_le K
  have hpos : 0 < Module.finrank K (CyclotomicField 4 K) := Module.finrank_pos
  by_contra h
  have hone : Module.finrank K (CyclotomicField 4 K) = 1 := by omega
  have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hone).2
  obtain ⟨x, hx⟩ := hsurj (IsCyclotomicExtension.zeta 4 K (CyclotomicField 4 K))
  exact totallyReal_no_primitive_four K ⟨x,
    ((IsPrimitiveRoot.map_iff_of_injective (algebraMap K (CyclotomicField 4 K)).injective).1
      (hx ▸ IsCyclotomicExtension.zeta_spec 4 K (CyclotomicField 4 K)))⟩

private theorem eq_one_or_eq_of_card_two {G : Type*} [Group G] (hG : Nat.card G = 2)
    {σ : G} (hσ : σ ≠ 1) (τ : G) : τ = 1 ∨ τ = σ := by
  by_cases hτ : τ = 1
  · exact Or.inl hτ
  · exact Or.inr (ExistsUnique.unique ((Nat.card_eq_two_iff' 1).1 hG) hτ hσ)

private theorem exists_complex_conjugation (K E : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E] :
    ∃ σ : E ≃ₐ[K] E, ∀ {n : ℕ} [NeZero n] {ζ : E}, ζ ^ n = 1 → σ ζ = ζ⁻¹ := by
  let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  let ψ := NumberField.ComplexEmbedding.conjugate φ
  have hcomp : φ.comp (algebraMap K E) = ψ.comp (algebraMap K E) :=
    (NumberField.ComplexEmbedding.isReal_iff.1
      (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap K E)))).symm
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ ψ hcomp
  have hconj : NumberField.ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  refine ⟨σ.symm, fun {n} _ {ζ} hζ => φ.injective ?_⟩
  rw [hconj.eq, map_inv₀]
  exact complex_conj_of_pow_eq_one (by rw [← map_pow, hζ, map_one] : φ ζ ^ n = 1)

private noncomputable def cyclotomicEmbedding {F B E : Type*}
    [Field F] [Field B] [Field E] [Algebra F B] [Algebra F E]
    {n : ℕ} [IsCyclotomicExtension {n} F B] {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    B →ₐ[F] E := by
  let e := Classical.choice (IsCyclotomicExtension.nonempty_algEquiv_adjoin_of_exists_isPrimitiveRoot
    {n} F B E (fun m hm _ => by
      rw [Set.mem_singleton_iff] at hm
      subst m
      exact ⟨ζ, hζ⟩))
  exact (IntermediateField.adjoin F {x : E | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ x ^ m = 1}).val.comp
    e.toAlgHom

private theorem cyclotomic_degree_le_of_primitiveRoot {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {n : ℕ} [NeZero n] {ζ : E}
    (hζ : IsPrimitiveRoot ζ n) :
    Module.finrank F (CyclotomicField n F) ≤ Module.finrank F E :=
  let e : CyclotomicField n F →ₐ[F] E := cyclotomicEmbedding hζ
  e.toLinearMap.finrank_le_finrank_of_injective e.injective

private theorem primitive_of_square_twoPower {E : Type*} [Field E] {s : ℕ}
    (hs : 1 ≤ s) {θ : E} (hsq : IsPrimitiveRoot (θ ^ 2) (2 ^ s)) :
    IsPrimitiveRoot θ (2 ^ (s + 1)) := by
  have hθ : θ ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ', pow_mul, hsq.pow_eq_one]
  have hnot : θ ^ (2 ^ s) ≠ 1 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    rw [hr, pow_succ', pow_mul]
    intro heq
    have hprim : IsPrimitiveRoot (θ ^ 2) (2 ^ (r + 1)) := by simpa only [hr] using hsq
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)))
      (Nat.le_of_dvd (by positivity) (hprim.dvd_of_pow_eq_one _ heq))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← orderOf_eq_prime_pow hnot hθ]
  exact IsPrimitiveRoot.orderOf θ

private theorem exists_primitive_square_lift {E : Type*} [Field E] {s : ℕ}
    (hs : 1 ≤ s) {ζ δ : E} (hζ : IsPrimitiveRoot ζ (2 ^ s))
    (hδ : IsPrimitiveRoot δ (2 ^ (s + 1))) :
    ∃ θ : E, θ ^ 2 = ζ ∧ IsPrimitiveRoot θ (2 ^ (s + 1)) := by
  let : NeZero (2 ^ s) := ⟨by positivity⟩
  have hδ₂ : IsPrimitiveRoot (δ ^ 2) (2 ^ s) :=
    hδ.pow (by positivity) (by rw [pow_succ'])
  obtain ⟨j, -, hj⟩ := hδ₂.eq_pow_of_pow_eq_one hζ.pow_eq_one
  let θ := δ ^ j
  have hsq : θ ^ 2 = ζ := by
    dsimp [θ]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hj]
  exact ⟨θ, hsq, primitive_of_square_twoPower hs (hsq.symm ▸ hζ)⟩

private theorem cyclotomicExtension_of_primitiveRoot_in_four {F E : Type*}
    [Field F] [Field E] [Algebra F E] [IsCyclotomicExtension {4} F E]
    {s : ℕ} (hs : 2 ≤ s) {ζ : E} (hζ : IsPrimitiveRoot ζ (2 ^ s)) :
    IsCyclotomicExtension {2 ^ s} F E := by
  let : NeZero (2 ^ s) := ⟨by positivity⟩
  have hi := IsCyclotomicExtension.zeta_spec 4 F E
  have hζ₄ : IsPrimitiveRoot (ζ ^ (2 ^ (s - 2))) 4 := primitive_twoPower_of_le hζ hs
  obtain ⟨j, -, hj⟩ := hζ₄.eq_pow_of_pow_eq_one hi.pow_eq_one
  have hgen : Algebra.adjoin F ({ζ} : Set E) = ⊤ := by
    refine top_unique ?_
    rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top hi]
    refine Algebra.adjoin_le ?_
    rw [Set.singleton_subset_iff, ← hj]
    exact pow_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton ζ)) _) _
  refine (IsCyclotomicExtension.iff_adjoin_eq_top _ _ _).2 ⟨?_, ?_⟩
  · intro n hn _
    rw [Set.mem_singleton_iff] at hn
    exact ⟨ζ, hn.symm ▸ hζ⟩
  · refine top_unique ?_
    rw [← hgen]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2
      ⟨2 ^ s, Set.mem_singleton _, NeZero.ne _, hζ.pow_eq_one⟩)

private theorem finrank_le_two_of_square {F E D : Type*}
    [Field F] [Field E] [Field D] [Algebra F E] [Algebra F D] [Algebra E D]
    [IsScalarTower F E D] [FiniteDimensional E D]
    {θ : D} {ζ : E} (hgen : Algebra.adjoin F ({θ} : Set D) = ⊤)
    (hsq : θ ^ 2 = algebraMap E D ζ) : Module.finrank E D ≤ 2 := by
  have hmem : θ ∈ Algebra.adjoin E ({θ} : Set D) := Algebra.subset_adjoin (Set.mem_singleton θ)
  have hle : Algebra.adjoin F ({θ} : Set D) ≤ (Algebra.adjoin E {θ}).restrictScalars F :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hmem)
  have hgen' : Algebra.adjoin E ({θ} : Set D) = ⊤ := by
    rw [hgen] at hle
    exact top_unique fun x _ => hle (Algebra.mem_top : x ∈ (⊤ : Subalgebra F D))
  have hp : aeval θ (X ^ 2 - C ζ : E[X]) = 0 := by
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using hsq
  have hi := Algebra.IsIntegral.isIntegral (R := E) θ
  calc
    Module.finrank E D = (minpoly E θ).natDegree := by
      rw [(PowerBasis.ofAdjoinEqTop hi hgen').finrank, PowerBasis.ofAdjoinEqTop_dim]
    _ ≤ (X ^ 2 - C ζ : E[X]).natDegree :=
      natDegree_le_of_dvd (minpoly.dvd E θ hp) (X_pow_sub_C_ne_zero (by decide) ζ)
    _ = 2 := natDegree_X_pow_sub_C

private theorem next_twoPower_degree {F : Type} {E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {s : ℕ} (hs : 1 ≤ s)
    [IsCyclotomicExtension {2 ^ s} F E] :
    ((∃ θ : E, IsPrimitiveRoot θ (2 ^ (s + 1))) ∧
      TwoPowerCyclotomicDegree F (s + 1) = Module.finrank F E) ∨
    ((¬ ∃ θ : E, IsPrimitiveRoot θ (2 ^ (s + 1))) ∧
      TwoPowerCyclotomicDegree F (s + 1) = Module.finrank F E * 2) := by
  let : NeZero (2 ^ s) := ⟨by positivity⟩
  let : NeZero (2 ^ (s + 1)) := ⟨by positivity⟩
  let D := CyclotomicField (2 ^ (s + 1)) F
  let : FiniteDimensional F D := IsCyclotomicExtension.finite_of_singleton (2 ^ (s + 1)) F D
  let : FiniteDimensional F E := IsCyclotomicExtension.finite_of_singleton (2 ^ s) F E
  let δ := IsCyclotomicExtension.zeta (2 ^ (s + 1)) F D
  have hδ := IsCyclotomicExtension.zeta_spec (2 ^ (s + 1)) F D
  have hδ₂ : IsPrimitiveRoot (δ ^ 2) (2 ^ s) :=
    hδ.pow (by positivity) (by rw [pow_succ'])
  let e : E →ₐ[F] D := cyclotomicEmbedding hδ₂
  have hle := e.toLinearMap.finrank_le_finrank_of_injective e.injective
  change Module.finrank F E ≤ TwoPowerCyclotomicDegree F (s + 1) at hle
  by_cases h : ∃ θ : E, IsPrimitiveRoot θ (2 ^ (s + 1))
  · obtain ⟨θ, hθ⟩ := h
    exact Or.inl ⟨⟨θ, hθ⟩, le_antisymm (cyclotomic_degree_le_of_primitiveRoot hθ) hle⟩
  · let : Algebra E D := e.toRingHom.toAlgebra
    let : IsScalarTower F E D := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
    let : FiniteDimensional E D := FiniteDimensional.right F E D
    let ζ := IsCyclotomicExtension.zeta (2 ^ s) F E
    have hζ := IsCyclotomicExtension.zeta_spec (2 ^ s) F E
    obtain ⟨θ, hθsq, hθ⟩ :=
      exists_primitive_square_lift hs (hζ.map_of_injective e.injective) hδ
    have hd : Module.finrank E D ≤ 2 := by
      change θ ^ 2 = algebraMap E D ζ at hθsq
      exact finrank_le_two_of_square (F := F)
        (IsCyclotomicExtension.adjoin_primitive_root_eq_top hθ) hθsq
    have hne : Module.finrank E D ≠ 1 := fun hd' => by
      obtain ⟨x, hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hd').2 θ
      exact h ⟨x, (IsPrimitiveRoot.map_iff_of_injective (algebraMap E D).injective).1 (hx ▸ hθ)⟩
    have hpos : 0 < Module.finrank E D := Module.finrank_pos
    have hd' : Module.finrank E D = 2 := by omega
    exact Or.inr ⟨h, by rw [← hd', Module.finrank_mul_finrank F E D]; rfl⟩

private theorem cyclotomic_aut_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [IsCyclotomicExtension {n} F E] {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    {σ τ : E ≃ₐ[F] E} (h : σ ζ = τ ζ) : σ = τ := by
  apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq {n} F E
  intro r hr _
  rw [Set.mem_singleton_iff] at hr
  subst r
  exact ⟨ζ, hζ, h⟩

private theorem primitive_four_ne_inv {E : Type*} [Field E] {i : E}
    (hi : IsPrimitiveRoot i 4) : i ≠ i⁻¹ := by
  intro heq
  have hi0 := hi.ne_zero (by decide)
  have hpow : i ^ 2 = 1 := by
    calc
      i ^ 2 = i * i := pow_two i
      _ = i * i⁻¹ := congrArg (i * ·) heq
      _ = 1 := mul_inv_cancel₀ hi0
  exact (by decide : ¬ 4 ∣ 2) (hi.dvd_of_pow_eq_one _ hpow)

private theorem exists_pow_eq_of_quadratic_fixed {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hcard : Nat.card (E ≃ₐ[F] E) = 2) {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {m : ℕ} {a : F} {A : E} (hA : A ^ m = algebraMap F E a) (hfix : σ A = A) :
    ∃ b : F, b ^ m = a := by
  have hmem : A ∈ Set.range (algebraMap F E) :=
    (IsGalois.mem_range_algebraMap_iff_fixed A).2 fun τ => by
      rcases eq_one_or_eq_of_card_two hcard hσ τ with rfl | rfl
      · rfl
      · exact hfix
  obtain ⟨b, rfl⟩ := hmem
  exact ⟨b, (algebraMap F E).injective (by simpa only [map_pow] using hA)⟩

private theorem restriction_of_quadratic {K B F D : Type*}
    [Field K] [Field B] [Field F] [Field D] [Algebra K B] [Algebra K F] [Algebra F D]
    [Algebra K D] [Algebra B D] [IsScalarTower K B D] [IsScalarTower K F D] [Normal K B]
    (hcard : Nat.card (B ≃ₐ[K] B) = 2) {σ : B ≃ₐ[K] B} (hσ : σ ≠ 1)
    (τ : D ≃ₐ[F] D) :
    (∀ x : B, τ (algebraMap B D x) = algebraMap B D x) ∨
    (∀ x : B, τ (algebraMap B D x) = algebraMap B D (σ x)) := by
  let ρ := τ.restrictScalars K
  have hcomm (x : B) : τ (algebraMap B D x) = algebraMap B D (ρ.restrictNormal B x) :=
    (AlgEquiv.restrictNormal_commutes ρ B x).symm
  rcases eq_one_or_eq_of_card_two hcard hσ (ρ.restrictNormal B) with heq | heq
  · exact Or.inl fun x => by rw [hcomm, heq, AlgEquiv.one_apply]
  · exact Or.inr fun x => by rw [hcomm, heq]

private theorem ratio_pow_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} {A : E} (hA0 : A ≠ 0) {a : F} (hA : A ^ m = algebraMap F E a)
    (σ : E ≃ₐ[F] E) : (σ A / A) ^ m = 1 := by
  rw [div_pow, ← map_pow, hA, σ.commutes, ← hA, div_self (pow_ne_zero _ hA0)]

private theorem ratio_of_square_isPrimitiveRoot {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s : ℕ} (hs : 2 ≤ s) {ζ θ : E} (hζ : IsPrimitiveRoot ζ (2 ^ s))
    (hsq : θ ^ 2 = ζ) (τ : E ≃ₐ[F] E) (hτ : τ ζ = ζ⁻¹) :
    IsPrimitiveRoot (τ θ / θ) (2 ^ s) := by
  have heq : (τ θ / θ) ^ 2 = (ζ⁻¹) ^ 2 := by
    rw [div_pow, ← map_pow, hsq, hτ, div_eq_mul_inv, ← pow_two]
  have hprim : IsPrimitiveRoot ((ζ⁻¹) ^ 2) (2 ^ (s - 1)) := by
    simpa only [show s - (s - 1) = 1 by omega, pow_one] using
      primitive_twoPower_of_le hζ.inv (r := s - 1) (by omega)
  simpa only [Nat.sub_add_cancel (show 1 ≤ s by omega)] using
    primitive_of_square_twoPower (show 1 ≤ s - 1 by omega) (heq.symm ▸ hprim)

private theorem exists_pow_eq_of_quadratic_twist {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hcard : Nat.card (E ≃ₐ[F] E) = 2) {τ : E ≃ₐ[F] E} (hτ : τ ≠ 1)
    {m n : ℕ} [NeZero n] {a : F} {A θ : E} (hA0 : A ≠ 0) (hθ0 : θ ≠ 0)
    (hA : A ^ m = algebraMap F E a) (hθ : θ ^ m = 1)
    (hprim : IsPrimitiveRoot (τ θ / θ) n) (hratio : (τ A / A) ^ n = 1) :
    ∃ b : F, b ^ m = a := by
  have hrinv : ((τ A / A)⁻¹) ^ n = 1 := by rw [inv_pow, hratio, inv_one]
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one hrinv
  apply exists_pow_eq_of_quadratic_fixed hcard hτ (A := θ ^ j * A)
  · rw [mul_pow, pow_right_comm θ, hθ, one_pow, one_mul, hA]
  · have hden : θ ^ j * A ≠ 0 := mul_ne_zero (pow_ne_zero _ hθ0) hA0
    have hratio0 : τ A / A ≠ 0 := div_ne_zero ((map_ne_zero τ).2 hA0) hA0
    have heq : τ (θ ^ j * A) / (θ ^ j * A) = 1 := by
      rw [map_mul, map_pow, mul_div_mul_comm, ← div_pow, hj, inv_mul_cancel₀ hratio0]
    exact (div_eq_one_iff_eq hden).1 heq

private theorem square_eq_one_of_action_on_square {F D : Type*}
    [Field F] [Field D] [Algebra F D] {n : ℕ} [IsCyclotomicExtension {n} F D]
    {δ : D} (hδ : IsPrimitiveRoot δ n) (τ : D ≃ₐ[F] D)
    (h : τ (δ ^ 2) = δ ^ 2 ∨ τ (δ ^ 2) = (δ ^ 2)⁻¹) : τ ^ 2 = 1 := by
  apply cyclotomic_aut_eq hδ
  simp only [pow_two τ, AlgEquiv.mul_apply, AlgEquiv.one_apply]
  rcases h with heq | heq
  · rw [map_pow] at heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with heq' | heq'
    · rw [heq', heq']
    · rw [heq', map_neg, heq', neg_neg]
  · rw [map_pow, ← inv_pow] at heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with heq' | heq'
    · rw [heq', map_inv₀, heq', inv_inv]
    · rw [heq', map_neg, map_inv₀, heq', inv_neg, inv_inv, neg_neg]

private theorem next_twoPower_degree_ne_four_of_nondyadic {K : Type} [Field K] [NumberField K]
    {B : Type*} [Field B] [Algebra K B] [IsCyclotomicExtension {4} K B] [Normal K B]
    (hcard : Nat.card (B ≃ₐ[K] B) = 2) {σ : B ≃ₐ[K] B} (hσ : σ ≠ 1)
    {s : ℕ} (hs : 2 ≤ s) {ζ : B} (hζ : IsPrimitiveRoot ζ (2 ^ s))
    (hσζ : σ ζ = ζ⁻¹) (v : FinitePlace K) (hv : (2 : 𝓞 K) ∉ v.asIdeal) :
    TwoPowerCyclotomicDegree (FiniteCompletion K v) (s + 1) ≠ 4 := by
  let : NeZero (2 ^ s) := ⟨by positivity⟩
  let : NeZero (2 ^ (s + 1)) := ⟨by positivity⟩
  let F := FiniteCompletion K v
  let D := CyclotomicField (2 ^ (s + 1)) F
  let : FiniteDimensional F D := IsCyclotomicExtension.finite_of_singleton (2 ^ (s + 1)) F D
  let : IsGalois F D := IsCyclotomicExtension.isGalois {2 ^ (s + 1)} F D
  let δ := IsCyclotomicExtension.zeta (2 ^ (s + 1)) F D
  have hδ := IsCyclotomicExtension.zeta_spec (2 ^ (s + 1)) F D
  have hδ₄ : IsPrimitiveRoot (δ ^ (2 ^ (s + 1 - 2))) 4 :=
    primitive_twoPower_of_le hδ (show 2 ≤ s + 1 by omega)
  let e : B →ₐ[K] D := cyclotomicEmbedding hδ₄
  let : Algebra B D := e.toRingHom.toAlgebra
  let : IsScalarTower K B D := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have hδ₂ : IsPrimitiveRoot (δ ^ 2) (2 ^ s) :=
    hδ.pow (by positivity) (by rw [pow_succ'])
  have hζD := hζ.map_of_injective (algebraMap B D).injective
  obtain ⟨j, -, hj⟩ := hζD.eq_pow_of_pow_eq_one hδ₂.pow_eq_one
  have hexp (τ : D ≃ₐ[F] D) : τ ^ 2 = 1 := by
    apply square_eq_one_of_action_on_square hδ τ
    rcases restriction_of_quadratic hcard hσ τ with hτ | hτ
    · exact Or.inl (by rw [← hj, map_pow, hτ])
    · exact Or.inr (by rw [← hj, map_pow, hτ, hσζ, map_inv₀, inv_pow])
  let O := v.adicCompletionIntegers K
  have h2 : (2 : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h
    apply hv
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply (Langlands.Global.CompletionResidue.adicResidueEquiv K v).injective
    simpa only [map_ofNat, map_zero] using h
  have hN : ((2 ^ (s + 1) : ℕ) : IsLocalRing.ResidueField O) ≠ 0 := by
    push_cast
    exact pow_ne_zero _ h2
  open Langlands.ClassFieldTheory.Global.UnramifiedCyclotomic
    Langlands.Global.CompletionPadic in
  obtain ⟨φ, hφ, -, -⟩ := exists_frobenius_coordinate (padicField v) D O
    (mem_adicCompletionIntegers_iff v) hN hδ.pow_eq_one
    (fun τ hτ => cyclotomic_aut_eq hδ (by simpa only [AlgEquiv.one_apply] using hτ))
  have hd : Module.finrank F D ∣ 2 := by
    rw [← IsGalois.card_aut_eq_finrank F D, ← orderOf_eq_card_of_forall_mem_zpowers hφ]
    exact orderOf_dvd_iff_pow_eq_one.2 (hexp φ)
  have hle : TwoPowerCyclotomicDegree F (s + 1) ≤ 2 := Nat.le_of_dvd (by decide) hd
  change TwoPowerCyclotomicDegree F (s + 1) ≠ 4
  exact fun h => by omega

private theorem local_power_iff_of_no_global_power {K B F : Type} [Field K] [Field B]
    [Field F] [CharZero F] [Algebra K B] [Algebra K F] [FiniteDimensional K B] [IsGalois K B]
    [IsCyclotomicExtension {4} K B]
    (hcard : Nat.card (B ≃ₐ[K] B) = 2) {σ : B ≃ₐ[K] B} (hσ : σ ≠ 1)
    {s t : ℕ} (hs : 2 ≤ s) (hst : s < t) {ζ : B} (hζ : IsPrimitiveRoot ζ (2 ^ s))
    (hσζ : σ ζ = ζ⁻¹) (hnext : ¬ ∃ δ : B, IsPrimitiveRoot δ (2 ^ (s + 1)))
    {a : K} (ha : a ≠ 0) {A : B} (hA : A ^ (2 ^ t) = algebraMap K B a)
    (hglobal : ¬ ∃ b : K, b ^ (2 ^ t) = a) :
    (∃ b : F, b ^ (2 ^ t) = algebraMap K F a) ↔ TwoPowerCyclotomicDegree F (s + 1) ≠ 4 := by
  let : NeZero (2 ^ s) := ⟨by positivity⟩
  let D := CyclotomicField 4 F
  let : FiniteDimensional F D := IsCyclotomicExtension.finite_of_singleton 4 F D
  let : IsGalois F D := IsCyclotomicExtension.isGalois {4} F D
  let e : B →ₐ[K] D := cyclotomicEmbedding (IsCyclotomicExtension.zeta_spec 4 F D)
  let : Algebra B D := e.toRingHom.toAlgebra
  let : IsScalarTower K B D := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let A' := algebraMap B D A
  have hAmap : A' ^ (2 ^ t) = algebraMap F D (algebraMap K F a) := by
    change (algebraMap B D A) ^ (2 ^ t) = _
    rw [← map_pow, hA, ← IsScalarTower.algebraMap_apply K B D, ← IsScalarTower.algebraMap_apply K F D]
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hA
    exact ((map_ne_zero (algebraMap K B)).2 ha) hA.symm
  have hA'0 : A' ≠ 0 := (map_ne_zero (algebraMap B D)).2 hA0
  have hζD := hζ.map_of_injective (algebraMap B D).injective
  let : IsCyclotomicExtension {2 ^ s} F D := cyclotomicExtension_of_primitiveRoot_in_four hs hζD
  have hdegrees := next_twoPower_degree (F := F) (E := D) (by omega : 1 ≤ s)
  by_cases hdim : Module.finrank F D = 1
  · have hnot : TwoPowerCyclotomicDegree F (s + 1) ≠ 4 := by
      rcases hdegrees with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h, hdim] <;> decide
    obtain ⟨b, hb⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hdim).2 A'
    have hb' : b ^ (2 ^ t) = algebraMap K F a := (algebraMap F D).injective (by
      rw [map_pow, hb, hAmap])
    exact ⟨fun _ => hnot, fun _ => ⟨b, hb'⟩⟩
  · have hdim' : Module.finrank F D = 2 := by
      have hle := finrank_cyclotomic_four_le F
      have hpos : 0 < Module.finrank F D := Module.finrank_pos
      change Module.finrank F D ≤ 2 at hle
      omega
    have hcard' := (IsGalois.card_aut_eq_finrank F D).trans hdim'
    obtain ⟨τ, hτ, -⟩ := (Nat.card_eq_two_iff' (1 : D ≃ₐ[F] D)).1 hcard'
    have haction : ∀ x : B, τ (algebraMap B D x) = algebraMap B D (σ x) := by
      apply (restriction_of_quadratic hcard hσ τ).resolve_left
      intro hid
      have hi := (IsCyclotomicExtension.zeta_spec 4 K B).map_of_injective
        (algebraMap B D).injective
      exact hτ (cyclotomic_aut_eq hi (by rw [hid, AlgEquiv.one_apply]))
    rcases hdegrees with ⟨⟨δ, hδ⟩, hd⟩ | ⟨hno, hd⟩
    · have hnot : TwoPowerCyclotomicDegree F (s + 1) ≠ 4 := by rw [hd, hdim']; decide
      refine ⟨fun _ => hnot, fun _ => ?_⟩
      obtain ⟨θ, hθsq, hθ⟩ := exists_primitive_square_lift (by omega) hζD hδ
      have hθm := (hθ.pow_eq_one_iff_dvd (2 ^ t)).2 (pow_dvd_pow 2 (by omega))
      have hτζ : τ (algebraMap B D ζ) = (algebraMap B D ζ)⁻¹ := by
        rw [haction, hσζ, map_inv₀]
      have hq : (τ A' / A') ^ (2 ^ s) = 1 := by
        change (τ (algebraMap B D A) / algebraMap B D A) ^ (2 ^ s) = 1
        rw [haction, ← map_div₀, ← map_pow,
          twoPower_eq_one_of_no_next_root hnext (ratio_pow_eq_one hA0 hA σ), map_one]
      exact exists_pow_eq_of_quadratic_twist hcard' hτ hA'0 (hθ.ne_zero (by positivity))
        hAmap hθm (ratio_of_square_isPrimitiveRoot hs hζD hθsq τ hτζ) hq
    · have hfour : TwoPowerCyclotomicDegree F (s + 1) = 4 := by rw [hd, hdim']
      refine ⟨?_, fun h => (h hfour).elim⟩
      rintro ⟨b, hb⟩
      exfalso
      have hq : (algebraMap F D b / A') ^ (2 ^ t) = 1 := by
        rw [div_pow, ← map_pow, hb, ← hAmap, div_self (pow_ne_zero _ hA'0)]
      obtain ⟨j, -, hj⟩ := hζD.eq_pow_of_pow_eq_one (twoPower_eq_one_of_no_next_root hno hq)
      let C := ζ ^ j * A
      have hCmap : algebraMap B D C = algebraMap F D b := by
        change algebraMap B D (ζ ^ j * A) = _
        rw [map_mul, map_pow, hj, div_mul_cancel₀ _ hA'0]
      have hCpow : C ^ (2 ^ t) = algebraMap K B a := (algebraMap B D).injective (by
        rw [map_pow, hCmap, ← map_pow, hb, ← IsScalarTower.algebraMap_apply K F D,
          ← IsScalarTower.algebraMap_apply K B D])
      have hCfix : σ C = C := (algebraMap B D).injective (by rw [← haction, hCmap, τ.commutes])
      exact hglobal (exists_pow_eq_of_quadratic_fixed hcard hσ hCpow hCfix)

/-- A power of two prescribed at all places outside a finite set is also a local power inside
that set when the exceptional dyadic set, if present, has a place outside the set. -/
theorem twoPower_local_descent
    (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (S : Finset (FinitePlace K)) (t : ℕ) (ht : 2 ≤ t)
    (hfree : HasFreeGrunwaldWangPlace K S (2 ^ t)) (a : K) (ha : a ≠ 0)
    (hlocal : ∀ v : FinitePlace K, v ∉ S → ∃ b : FiniteCompletion K v,
      b ^ (2 ^ t) = algebraMap K (FiniteCompletion K v) a) :
    ∀ v : S, ∃ b : FiniteCompletion K v.val,
      b ^ (2 ^ t) = algebraMap K (FiniteCompletion K v.val) a := by
  by_cases hglobal : ∃ b : K, b ^ (2 ^ t) = a
  · obtain ⟨b, hb⟩ := hglobal
    exact fun v => ⟨algebraMap K (FiniteCompletion K v.val) b, by rw [← map_pow, hb]⟩
  let B := CyclotomicField 4 K
  let : FiniteDimensional K B := IsCyclotomicExtension.finite_of_singleton 4 K B
  let : IsGalois K B := IsCyclotomicExtension.isGalois {4} K B
  have hi := IsCyclotomicExtension.zeta_spec 4 K B
  have hdim : Module.finrank K B = 2 := finrank_cyclotomic_four K
  have hcard := (IsGalois.card_aut_eq_finrank K B).trans hdim
  have hev := S.eventually_cofinite_notMem.mono hlocal
  have hroot : ∃ A : B, A ^ (2 ^ t) = algebraMap K B a := by
    simpa only [Nat.sub_add_cancel ht] using
      LocalPowerDescent.exists_pow_eq_of_primitiveRoot (n := t - 2) (k := 2)
        Nat.prime_two two_ne_zero (by decide) hi ((map_ne_zero (algebraMap K B)).2 ha)
        (by rw [Nat.sub_add_cancel ht]; exact LocalPowerDescent.eventually_pow_extension (E := B) hev)
  obtain ⟨A, hA⟩ := hroot
  obtain ⟨s, ζ, hs, hζ, hnext⟩ := exists_maximal_twoPower_root B ⟨_, hi⟩
  let : NeZero (2 ^ s) := ⟨by positivity⟩
  have hst : s < t := by
    by_contra h
    apply hglobal
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : IsCyclic (B ≃ₐ[K] B) := isCyclic_of_prime_card hcard
    exact LocalPowerDescent.exists_pow_eq_of_isCyclic (e := 1) Nat.prime_two
      (by rw [pow_one]; exact hdim) (by positivity)
      (primitive_twoPower_of_le hζ (show t ≤ s by omega)) ha hA hev
  obtain ⟨σ, hconj⟩ := exists_complex_conjugation K B
  have hσ : σ ≠ 1 := fun h =>
    primitive_four_ne_inv hi (by simpa only [h, AlgEquiv.one_apply] using hconj hi.pow_eq_one)
  have hσζ := hconj hζ.pow_eq_one
  have hdegree : TwoPowerCyclotomicDegree K (s + 1) = 4 := by
    let : IsCyclotomicExtension {2 ^ s} K B := cyclotomicExtension_of_primitiveRoot_in_four hs hζ
    rcases next_twoPower_degree (F := K) (E := B) (by omega : 1 ≤ s) with ⟨h, _⟩ | ⟨_, h⟩
    · exact (hnext h).elim
    · rw [h, hdim]
  have hsmaller (j : ℕ) (hj : j < s + 1) : TwoPowerCyclotomicDegree K j ≤ 2 := by
    let : NeZero (2 ^ j) := ⟨by positivity⟩
    exact (cyclotomic_degree_le_of_primitiveRoot
      (primitive_twoPower_of_le hζ (show j ≤ s by omega))).trans hdim.le
  have hcriterion (v : FinitePlace K) :
      (∃ b : FiniteCompletion K v, b ^ (2 ^ t) = algebraMap K (FiniteCompletion K v) a) ↔
        TwoPowerCyclotomicDegree (FiniteCompletion K v) (s + 1) ≠ 4 :=
    local_power_iff_of_no_global_power hcard hσ hs hst hζ hσζ hnext ha hA hglobal
  intro v
  by_contra hv
  have hvdegree : TwoPowerCyclotomicDegree (FiniteCompletion K v.val) (s + 1) = 4 := by
    by_contra h
    exact hv ((hcriterion v.val).2 h)
  have hvdyadic : (2 : 𝓞 K) ∈ v.val.asIdeal := by
    by_contra h
    exact next_twoPower_degree_ne_four_of_nondyadic hcard hσ hs hζ hσζ v.val h hvdegree
  obtain ⟨w, hwS, -, hwdegree⟩ := hfree (s + 1) (by omega) (pow_dvd_pow 2 (by omega))
    hdegree hsmaller ⟨v.val, hvdyadic, hvdegree⟩
  exact (hcriterion w).1 (hlocal w hwS) hwdegree

end Langlands.Global.Arithmetic
