import Langlands.Algebra.UnitaryDiscriminant.Lifts
import Langlands.GroupScheme.FiniteFieldTorsorPoint.LangAlgebra
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAlgebra
import Langlands.GroupScheme.Torus.FrobeniusTensorPower
import Langlands.GroupTheory.LangFixedOrbit

/-! # Matrix Lang equations over an algebraically closed field -/

noncomputable section

universe u

open Matrix MvPolynomial
open scoped BigOperators
open Langlands.GroupTheory Langlands.UnitaryDiscriminant
open Langlands.GroupScheme.CocharacterDescent
open Langlands.GroupScheme.FiniteFieldTorsorPoint
open Langlands.GroupScheme.GeneralLinear

namespace Langlands.BaseChange.Unitary

variable (k : Type u) [Field k] (p : ℕ) [ExpChar k p]

/-- The characteristic-power ring homomorphism on a test algebra. -/
def langPowerMap (e : ℕ) (A : Type u) [CommRing A] [Algebra k A] : A →+* A where
  toFun x := x ^ p ^ e
  map_one' := one_pow _
  map_zero' := zero_pow (pow_ne_zero _ (expChar_ne_zero k p))
  map_add' := add_pow_expChar_pow_of_algebra k p e
  map_mul' x y := mul_pow x y _

variable (n : Type) [Fintype n] [DecidableEq n]

/-- Entrywise characteristic power on invertible matrices. -/
abbrev langPowerGL (e : ℕ) (A : Type u) [CommRing A] [Algebra k A] : GL n A →* GL n A :=
  GeneralLinearGroup.map (langPowerMap k p e A)

private theorem langPowerGL_natural {A D : Type u} [CommRing A] [Algebra k A]
    [CommRing D] [Algebra k D] (e : ℕ) (f : A →ₐ[k] D) (g : GL n A) :
    GeneralLinearGroup.map f.toRingHom (langPowerGL k p n e A g) =
      langPowerGL k p n e D (GeneralLinearGroup.map f.toRingHom g) := by
  apply Units.ext
  ext i j
  change f (g i j ^ p ^ e) = f (g i j) ^ p ^ e
  exact map_pow f _ _

private theorem langPowerGL_twice (e : ℕ) (A : Type u) [CommRing A] [Algebra k A]
    (g : GL n A) :
    langPowerGL k p n e A (langPowerGL k p n e A g) = langPowerGL k p n (e + e) A g := by
  apply Units.ext
  ext i j
  change (g i j ^ p ^ e) ^ p ^ e = g i j ^ p ^ (e + e)
  rw [← pow_mul, pow_add]

local notation "B" => CoordinateRing n k
local notation "U" => universal n k

set_option maxHeartbeats 600000 in
private theorem coordinate_generates (ψ : B →ₐ[k] B) :
    Algebra.adjoin ψ.range (Set.range fun v : Coordinate n => quotient n k (X v)) = ⊤ := by
  let v : Coordinate n → B := fun i => quotient n k (X i)
  have h : Algebra.adjoin k (Set.range v) = ⊤ := by
    change Algebra.adjoin k (Set.range (quotient n k ∘ X)) = ⊤
    rw [Set.range_comp, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 Ideal.Quotient.mk_surjective
  rw [eq_top_iff] at h ⊢
  have hle : Algebra.adjoin k (Set.range v) ≤
      (Algebra.adjoin ψ.range (Set.range v)).restrictScalars k :=
    Algebra.adjoin_le (fun _ hx' => Algebra.subset_adjoin hx')
  intro x hx
  exact hle (h hx)

private theorem langPowerGL_integral_of_factor (e : ℕ) (he : 2 ≤ p ^ e)
    (ψ χ : B →ₐ[k] B)
    (hψ : classify (U⁻¹ * langPowerGL k p n e B U) = ψ.comp χ) :
    Algebra.IsIntegral ψ.range B := by
  let v : Coordinate n → B := fun i => quotient n k (X i)
  have : Finite (Coordinate n) := by
    let f : (n × n) ⊕ (n × n) → Coordinate n :=
      Sum.elim (fun ij => Coordinate.entry ij.1 ij.2)
        (fun ij => Coordinate.inverseEntry ij.1 ij.2)
    apply Finite.of_surjective f
    intro i
    cases i with
    | entry i j => exact ⟨Sum.inl (i, j), rfl⟩
    | inverseEntry i j => exact ⟨Sum.inr (i, j), rfl⟩
  let W : GL n B := point (ψ.comp χ)
  have hW : W = U⁻¹ * langPowerGL k p n e B U := by
    change point (ψ.comp χ) = _
    rw [← hψ, point_classify]
  have hprod : langPowerGL k p n e B U = U * W := by
    rw [hW, ← mul_assoc, mul_inv_cancel, one_mul]
  have hinv : langPowerGL k p n e B U⁻¹ = W⁻¹ * U⁻¹ := by
    rw [map_inv, hprod, _root_.mul_inv_rev]
  let S := Submodule.span ψ.range (insert 1 (Set.range v))
  have hsmul (i : Coordinate n) (x : B) :
      (ψ.comp χ x) * v i ∈ S := by
    let c : ψ.range := ⟨ψ.comp χ x, χ x, rfl⟩
    exact S.smul_mem c (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have : Module.Finite ψ.range B := finite_of_pow_mem_span v (coordinate_generates k n ψ) he (by
    intro a
    change v a ^ p ^ e ∈ S
    cases a with
    | entry i j =>
      change langPowerGL k p n e B U i j ∈ S
      rw [hprod]
      change (∑ l, v (Coordinate.entry i l) * ψ.comp χ (v (Coordinate.entry l j))) ∈ S
      apply S.sum_mem
      intro l _
      rw [mul_comm]
      exact hsmul _ _
    | inverseEntry i j =>
      change langPowerGL k p n e B U⁻¹ i j ∈ S
      rw [hinv]
      change (∑ l, ψ.comp χ (v (Coordinate.inverseEntry i l)) *
        v (Coordinate.inverseEntry l j)) ∈ S
      exact S.sum_mem fun l _ => hsmul _ _)
  exact Algebra.IsIntegral.of_finite ψ.range B

private theorem langSurjective_of_frobenius_factor [IsAlgClosed k] (e : ℕ)
    (he : 2 ≤ p ^ e) (t : GL n B →* GL n B) (t₀ : GL n k →* GL n k)
    (hnat : ∀ f : B →ₐ[k] k,
      GeneralLinearGroup.map f.toRingHom (t U) = t₀ (point f))
    (χ : B →ₐ[k] B)
    (hψ : classify (U⁻¹ * langPowerGL k p n e B U) = (classify (U⁻¹ * t U)).comp χ) :
    LangSurjective t₀ := by
  let ψ : B →ₐ[k] B := classify (U⁻¹ * t U)
  have : Algebra.IsIntegral ψ.range B := langPowerGL_integral_of_factor k p n e he ψ χ hψ
  have : Algebra.Smooth k B := coordinateRing_smooth n k
  intro a
  obtain ⟨f, hf⟩ := exists_comp_eq_of_isIntegral_range ψ (classify a)
  refine ⟨point f, ?_⟩
  have h := congrArg (point (R := k)) hf
  rwa [point_comp, show point ψ = U⁻¹ * t U from point_classify _, point_classify, map_mul,
    map_inv, hnat] at h

/-- Lang surjectivity for a characteristic power on invertible matrices. -/
theorem langSurjective_langPowerGL [IsAlgClosed k] (e : ℕ) (he : 2 ≤ p ^ e) :
    LangSurjective (langPowerGL k p n e k) := by
  apply langSurjective_of_frobenius_factor k p n e he (langPowerGL k p n e B) _
    (fun f => langPowerGL_natural k p n e f U) (AlgHom.id _ _)
  exact (AlgHom.comp_id _).symm

/-- Lang surjectivity for inverse transpose composed with a characteristic power. -/
theorem langSurjective_invTranspose_langPowerGL [IsAlgClosed k] (e : ℕ) (he : 2 ≤ p ^ e) :
    LangSurjective (invTranspose.comp (langPowerGL k p n e k)) := by
  let t : GL n B →* GL n B := invTranspose.comp (langPowerGL k p n e B)
  let W := U⁻¹ * t U
  let ψ : B →ₐ[k] B := classify W
  have htwice (g : GL n B) : t (t g) = langPowerGL k p n (e + e) B g := by
    change invTranspose (langPowerGL k p n e B (invTranspose (langPowerGL k p n e B g))) = _
    rw [← invTranspose_map, invTranspose_invTranspose, langPowerGL_twice]
  have hnat (f : B →ₐ[k] B) : GeneralLinearGroup.map f.toRingHom (t U) =
      t (point f) := by
    simp only [t, MonoidHom.comp_apply, invTranspose_map, langPowerGL_natural, point]
  have hstep : W * t W = U⁻¹ * t (t U) := by
    dsimp [W]
    rw [map_mul, map_inv, mul_assoc (U⁻¹), ← mul_assoc (t U), mul_inv_cancel, one_mul]
  have hfactor : classify (U⁻¹ * langPowerGL k p n (e + e) B U) =
      ψ.comp (classify (U * t U)) := by
    apply (homEquiv (R := k)).injective
    change point _ = point _
    rw [← htwice, ← hstep, point_classify, point_comp, point_classify,
      (map_mul (GeneralLinearGroup.map ψ.toRingHom) U (t U)), hnat]
    change W * t W = point ψ * t (point ψ)
    rw [show point ψ = W from point_classify _]
  have he' : 2 ≤ p ^ (e + e) := by
    rw [pow_add]
    exact he.trans (Nat.le_mul_of_pos_right _ (by omega))
  apply langSurjective_of_frobenius_factor k p n (e + e) he' t _ _ _ hfactor
  intro f
  simp only [t, MonoidHom.comp_apply, invTranspose_map, langPowerGL_natural, point]

private theorem exists_scalar_power_sub [IsAlgClosed k] (e : ℕ) (he : 2 ≤ p ^ e) (b : k) :
    ∃ x : k, langPowerMap k p e k x - x = b := by
  let f : Polynomial k := Polynomial.X ^ (p ^ e) - Polynomial.X - Polynomial.C b
  have hf : 0 < f.natDegree := by
    change 0 < (Polynomial.X ^ (p ^ e) - Polynomial.X - Polynomial.C b : Polynomial k).natDegree
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_X_pow]
      omega
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hf))
  refine ⟨x, sub_eq_zero.mp ?_⟩
  simpa [f, Polynomial.IsRoot, langPowerMap] using hx

/-- In coordinates, an invertible linear change followed by the characteristic power,
minus the identity, is onto. -/
theorem exists_linear_langPower_sub [IsAlgClosed k] (e : ℕ) (he : 2 ≤ p ^ e)
    (E : (n → k) ≃ₗ[k] (n → k)) (v : n → k) :
    ∃ x : n → k, E (langPowerMap k p e k ∘ x) - x = v := by
  let A : GL n k := Units.mapEquiv LinearMap.toMatrixAlgEquiv'.toMulEquiv
    (LinearMap.GeneralLinearGroup.ofLinearEquiv E)
  let P := langPowerMap k p e k
  obtain ⟨C, hC⟩ := langSurjective_langPowerGL k p n e he A
  have hCA : (C : Matrix n n k) * (A : Matrix n n k) = (C : Matrix n n k).map P := by
    have h := congrArg (fun g : GL n k => C * g) hC
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h
    exact congrArg Units.val h.symm
  have hA (x : n → k) : A.val *ᵥ x = E x :=
    LinearMap.toMatrix'_mulVec E.toLinearMap x
  let D := (GeneralLinearGroup.toLin C).toLinearEquiv
  choose y hy using fun i => exists_scalar_power_sub k p e he ((C.val *ᵥ v) i)
  let x := D.symm y
  have hx : C.val *ᵥ x = y := D.apply_symm_apply _
  have hmap : (C.val.map P) *ᵥ (P ∘ x) = P ∘ y := by
    funext i
    rw [← RingHom.map_mulVec, hx]
    rfl
  refine ⟨x, D.injective ?_⟩
  change C.val *ᵥ (E (P ∘ x) - x) = C.val *ᵥ v
  rw [← hA, mulVec_sub, mulVec_mulVec, hCA, hx, hmap]
  exact funext hy

/-- The additive Lang equation on matrices for a linear automorphism times a
characteristic power. -/
theorem exists_matrix_langPower_sub [IsAlgClosed k] (e : ℕ) (he : 2 ≤ p ^ e)
    (E : Matrix n n k ≃ₗ[k] Matrix n n k) (v : Matrix n n k) :
    ∃ x : Matrix n n k, E (x.map (langPowerMap k p e k)) - x = v := by
  let c : Matrix n n k ≃ₗ[k] (n × n → k) :=
    { toFun := fun M ij => M ij.1 ij.2
      invFun := fun x => Matrix.of fun i j => x (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨x, hx⟩ := exists_linear_langPower_sub k p (n × n) e he
    ((c.symm.trans E).trans c) (c v)
  refine ⟨c.symm x, c.injective ?_⟩
  rw [map_sub]
  change c (E (c.symm (langPowerMap k p e k ∘ x))) - c (c.symm x) = c v
  exact hx

/-- An additive equation with invertible linear coefficients on the ordinary
and characteristic-power terms. -/
theorem exists_matrix_langPower_add [IsAlgClosed k] (e : ℕ) (he : 2 ≤ p ^ e)
    (E D : Matrix n n k ≃ₗ[k] Matrix n n k) (v : Matrix n n k) :
    ∃ x : Matrix n n k, E (x.map (langPowerMap k p e k)) + D x = v := by
  let N : Matrix n n k ≃ₗ[k] Matrix n n k := LinearEquiv.neg k
  obtain ⟨x, hx⟩ := exists_matrix_langPower_sub k p n e he
    ((E.trans N).trans D.symm) (-D.symm v)
  have h := congrArg (fun z => -(D z)) hx
  refine ⟨x, ?_⟩
  rw [add_comm]
  simpa [N, sub_eq_add_neg, neg_add] using h

end Langlands.BaseChange.Unitary
