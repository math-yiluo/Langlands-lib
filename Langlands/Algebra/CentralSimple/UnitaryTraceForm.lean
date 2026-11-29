import Langlands.Shimura.Unitary.FiniteModels
import Langlands.GroupScheme.Quaternionic.Involution
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.MinpolyDiv
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! # A Hermitian trace form on a field with involution over a quadratic extension -/

noncomputable section

set_option linter.unusedSectionVars false

open Polynomial Module

namespace Langlands.CentralSimple.UnitaryTraceForm

open Langlands.GroupScheme.Quaternionic Langlands.Shimura Langlands.Shimura.FiniteUnitary

variable {F E P : Type*} [Field F] [Field E] [Field P] [Algebra F E] [Algebra E P]
  [Algebra F P] [IsScalarTower F E P]

section Involution

variable (σ : FirstKindInvolution F P)

/-- On a field, an involution of the first kind is an automorphism. -/
def toAlgEquiv : P ≃ₐ[F] P where
  toFun := σ
  invFun := σ
  left_inv := σ.apply_apply
  right_inv := σ.apply_apply
  map_mul' x y := by rw [σ.map_mul, mul_comm]
  map_add' := σ.map_add
  commutes' := σ.map_algebraMap

@[simp] theorem toAlgEquiv_apply (x : P) : toAlgEquiv σ x = σ x := rfl

end Involution

/-- An involutive automorphism of a commutative algebra, as an algebra involution. -/
def involutionOfAlgEquiv (c : E ≃ₐ[F] E) (hc : Function.Involutive c) :
    AlgebraInvolution F E where
  linear := c.toLinearMap
  map_one := map_one c
  map_mul a b := by
    change c (a * b) = c b * c a
    rw [map_mul, mul_comm]
  involutive := hc

@[simp] theorem involutionOfAlgEquiv_apply (c : E ≃ₐ[F] E) (hc : Function.Involutive c)
    (x : E) : involutionOfAlgEquiv c hc x = c x := rfl

variable (c : E ≃ₐ[F] E) (σ : FirstKindInvolution F P)
  (hσ : ∀ e : E, σ (algebraMap E P e) = algebraMap E P (c e))

omit [IsScalarTower F E P] in
include hσ in
theorem sigma_smul (e : E) (x : P) : σ (e • x) = c e • σ x := by
  rw [Algebra.smul_def, Algebra.smul_def, σ.map_mul, hσ, mul_comm]

omit [IsScalarTower F E P] in
include hσ in
/-- The involution commutes with polynomial evaluation up to conjugating coefficients. -/
theorem sigma_aeval (x : P) (p : E[X]) :
    σ (aeval x p) = aeval (σ x) (p.map (c : E →+* E)) := by
  let s : P →+* P := (toAlgEquiv σ).toRingEquiv.toRingHom
  have h1 : σ (aeval x p) = s (p.eval₂ (algebraMap E P) x) := rfl
  rw [h1, Polynomial.hom_eval₂, aeval_def, Polynomial.eval₂_map]
  congr 1
  ext e
  exact hσ e

variable [CharZero F] [FiniteDimensional F E] [FiniteDimensional E P]

include hσ in
/-- A field with an involution that acts nontrivially on `E` is generated over `E` by an
element fixed by the involution. -/
theorem exists_fixed_generator (hc1 : c ≠ 1) :
    ∃ θ : P, σ θ = θ ∧ IntermediateField.adjoin E {θ} = ⊤ := by
  classical
  have : FiniteDimensional F P := Module.Finite.trans E P
  let g := toAlgEquiv σ
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, c e₀ ≠ e₀ := by
    by_contra h
    push Not at h
    exact hc1 (AlgEquiv.ext h)
  have hmove : g (algebraMap E P e₀) ≠ algebraMap E P e₀ := by
    rw [toAlgEquiv_apply, hσ]
    exact fun h => he₀ ((algebraMap E P).injective h)
  have hg1 : g ≠ 1 := fun h => hmove (by rw [h]; rfl)
  have hg2 : g ^ 2 = 1 := by
    ext x
    simp [pow_two, g]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf g = 2 := orderOf_eq_prime hg2 hg1
  let M0 := IntermediateField.fixedField (Subgroup.zpowers g)
  have hM0 : finrank M0 P = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F M0
  refine ⟨α, ?_, ?_⟩
  · exact (IntermediateField.mem_fixedField_iff _ _).1 α.2 g (Subgroup.mem_zpowers g)
  have hM0eq : M0 = IntermediateField.adjoin F {(α : P)} := by
    calc M0 = IntermediateField.lift (⊤ : IntermediateField F M0) :=
          (IntermediateField.lift_top (K := M0)).symm
      _ = _ := by rw [← hα, IntermediateField.lift_adjoin, Set.image_singleton]
  let N := (IntermediateField.adjoin E {(α : P)}).restrictScalars F
  have hle : M0 ≤ N := by
    rw [hM0eq, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self E (α : P)
  have hne : M0 ≠ N := by
    intro h
    have hmem : algebraMap E P e₀ ∈ N :=
      (IntermediateField.adjoin E {(α : P)}).algebraMap_mem e₀
    rw [← h] at hmem
    exact hmove ((IntermediateField.mem_fixedField_iff _ _).1 hmem g (Subgroup.mem_zpowers g))
  let N' := IntermediateField.extendScalars hle
  have hN'bot : N' ≠ ⊥ := by
    intro h
    apply hne
    have h' : N'.restrictScalars F = (⊥ : IntermediateField M0 P).restrictScalars F := by
      rw [h]
    rw [IntermediateField.extendScalars_restrictScalars,
      IntermediateField.restrictScalars_bot_eq_self] at h'
    exact h'.symm
  have hmul := Module.finrank_mul_finrank M0 N' P
  rw [hM0] at hmul
  have h1 : finrank M0 N' ≠ 1 := fun h => hN'bot (IntermediateField.finrank_eq_one_iff.1 h)
  have h0 : 0 < finrank M0 N' := Module.finrank_pos
  have h0' : 0 < finrank N' P := Module.finrank_pos
  have h2 : finrank M0 N' = 2 := by
    have hd : finrank M0 N' ∣ 2 := ⟨_, hmul.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact absurd h h1
    · exact h
  have htop : N' = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top', hM0, h2]
  have hN : N = ⊤ := by
    rw [← IntermediateField.extendScalars_restrictScalars hle]
    change N'.restrictScalars F = ⊤
    rw [htop, IntermediateField.restrictScalars_top]
  exact (IntermediateField.restrictScalars_eq_top_iff).1 hN


section Construction

variable {θ : P} (hθσ : σ θ = θ) (hθ : IntermediateField.adjoin E {θ} = ⊤)

/-- The power basis of a generator. -/
def powerBasis (hθ : IntermediateField.adjoin E {θ} = ⊤) : PowerBasis E P :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral θ) hθ

omit [CharZero F] [FiniteDimensional F E] in
@[simp] theorem powerBasis_gen : (powerBasis hθ).gen = θ :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ hθ

/-- The powers `1, θ, …, θ^{n-1}` as a basis indexed by `Fin (finrank E P)`. -/
def powBasis (hθ : IntermediateField.adjoin E {θ} = ⊤) : Basis (Fin (finrank E P)) E P :=
  (powerBasis hθ).basis.reindex (finCongr (powerBasis hθ).finrank.symm)

omit [CharZero F] [FiniteDimensional F E] in
theorem powBasis_apply (i : Fin (finrank E P)) : powBasis hθ i = θ ^ (i : ℕ) := by
  simp [powBasis, PowerBasis.coe_basis]

variable (E) in
/-- The weight `1 / f'(θ)`, with `f` the minimal polynomial of `θ` over `E`. -/
def weight (θ : P) : P := (aeval θ (derivative (minpoly E θ)))⁻¹

include hσ hθσ in
omit [CharZero F] [FiniteDimensional F E] [FiniteDimensional E P] [IsScalarTower F E P] in
theorem minpoly_map_conj [FiniteDimensional E P] :
    (minpoly E θ).map (c : E →+* E) = minpoly E θ := by
  have hint : IsIntegral E θ := Algebra.IsIntegral.isIntegral θ
  have hm : ((minpoly E θ).map (c : E →+* E)).Monic := (minpoly.monic hint).map _
  have hroot : aeval θ ((minpoly E θ).map (c : E →+* E)) = 0 := by
    have h := sigma_aeval c σ hσ θ (minpoly E θ)
    rw [minpoly.aeval, σ.map_zero, hθσ] at h
    exact h.symm
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd E θ hroot) ?_
  rw [Polynomial.natDegree_map]

include hσ hθσ in
omit [CharZero F] [FiniteDimensional F E] in
theorem sigma_weight : σ (weight E θ) = weight E θ := by
  have h := sigma_aeval c σ hσ θ (derivative (minpoly E θ))
  rw [hθσ, ← Polynomial.derivative_map, minpoly_map_conj c σ hσ hθσ] at h
  change (toAlgEquiv σ) (aeval θ (derivative (minpoly E θ)))⁻¹ = _
  rw [map_inv₀, toAlgEquiv_apply, h]
  rfl

include hθ in
omit [CharZero F] [FiniteDimensional F E] in
/-- Euler's formula: `Tr(θ^k / f'(θ)) = δ_{k, n-1}` for `k < n`. -/
theorem trace_pow_mul_weight [CharZero E] {k : ℕ} (hk : k < finrank E P) :
    Algebra.trace E P (θ ^ k * weight E θ) = if k = finrank E P - 1 then 1 else 0 := by
  classical
  let pb := powerBasis hθ
  have hint : IsIntegral E θ := Algebra.IsIntegral.isIntegral θ
  have hdim : pb.dim = finrank E P := pb.finrank.symm
  have hpos : 0 < pb.dim := pb.dim_pos
  let i₀ : Fin pb.dim := ⟨pb.dim - 1, by omega⟩
  have hcoeff : (minpolyDiv E θ).coeff (pb.dim - 1) = 1 := by
    have hdeg : (minpolyDiv E θ).natDegree = pb.dim - 1 := by
      rw [natDegree_minpolyDiv, ← powerBasis_gen hθ, pb.natDegree_minpoly]
    rw [← hdeg]
    exact (minpolyDiv_monic hint).coeff_natDegree
  have hdual : pb.basis.traceDual i₀ = weight E θ := by
    rw [Module.Basis.traceDual_powerBasis_eq, powerBasis_gen hθ]
    change (minpolyDiv E θ).coeff (pb.dim - 1) / _ = _
    rw [hcoeff, one_div]
    rfl
  have h := pb.basis.trace_traceDual_mul i₀ ⟨k, by omega⟩
  rw [hdual, PowerBasis.coe_basis, powerBasis_gen hθ, mul_comm] at h
  rw [h]
  simp only [i₀, Fin.ext_iff, hdim]

include hσ hθσ in
theorem sigma_powBasis (i : Fin (finrank E P)) : σ (powBasis hθ i) = powBasis hθ i := by
  rw [powBasis_apply]
  change toAlgEquiv σ (θ ^ (i : ℕ)) = _
  rw [map_pow, toAlgEquiv_apply, hθσ]

include hσ hθσ in
/-- In the σ-fixed basis, σ conjugates coordinates. -/
theorem repr_sigma (x : P) (i : Fin (finrank E P)) :
    (powBasis hθ).repr (σ x) i = c ((powBasis hθ).repr x i) := by
  set b := powBasis hθ
  have hx : σ x = ∑ j, c (b.repr x j) • b j := by
    conv_lhs => rw [← b.sum_repr x]
    rw [σ.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sigma_smul c σ hσ, sigma_powBasis c σ hσ hθσ hθ]
  rw [hx, b.repr_sum_self]

/-- The regular representation in the basis of powers of `θ`. -/
def regular (hθ : IntermediateField.adjoin E {θ} = ⊤) :
    P →ₐ[E] Matrix (Fin (finrank E P)) (Fin (finrank E P)) E :=
  Algebra.leftMulMatrix (powBasis hθ)

theorem regular_injective : Function.Injective (regular hθ) :=
  Algebra.leftMulMatrix_injective _

include hσ hθσ in
theorem regular_sigma (x : P) : regular hθ (σ x) = (regular hθ x).map c := by
  ext i j
  rw [Matrix.map_apply, regular, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, ← sigma_powBasis c σ hσ hθσ hθ j]
  change (powBasis hθ).repr (toAlgEquiv σ x * toAlgEquiv σ (powBasis hθ j)) i = _
  rw [← map_mul, toAlgEquiv_apply, repr_sigma c σ hσ hθσ hθ, sigma_powBasis c σ hσ hθσ hθ]

include hσ hθσ hθ in
theorem trace_sigma (x : P) : Algebra.trace E P (σ x) = c (Algebra.trace E P x) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (powBasis hθ), Algebra.trace_eq_matrix_trace (powBasis hθ)]
  change Matrix.trace (regular hθ (σ x)) = c (Matrix.trace (regular hθ x))
  rw [regular_sigma c σ hσ hθσ hθ, Matrix.trace, Matrix.trace, map_sum]
  rfl

/-- The Gram matrix of the trace form `(x, y) ↦ Tr(σ(x) y / f'(θ))` in the basis of powers. -/
def gram (hθ : IntermediateField.adjoin E {θ} = ⊤) :
    Matrix (Fin (finrank E P)) (Fin (finrank E P)) E :=
  fun i j => Algebra.trace E P (powBasis hθ i * powBasis hθ j * weight E θ)

include hσ hθσ in
theorem gram_map : (gram hθ).map c = gram hθ := by
  ext i j
  rw [Matrix.map_apply, gram, ← trace_sigma c σ hσ hθσ hθ]
  congr 1
  change toAlgEquiv σ _ = _
  rw [map_mul, map_mul, toAlgEquiv_apply, toAlgEquiv_apply, toAlgEquiv_apply,
    sigma_powBasis c σ hσ hθσ hθ, sigma_powBasis c σ hσ hθσ hθ, sigma_weight c σ hσ hθσ]

theorem gram_symm (i j : Fin (finrank E P)) : gram hθ i j = gram hθ j i := by
  simp only [gram, mul_comm (powBasis hθ i)]

private theorem sum_repr_mul (f : P →ₗ[E] E) (u : P) :
    ∑ k, (powBasis hθ).repr u k * f (powBasis hθ k) = f u := by
  calc ∑ k, (powBasis hθ).repr u k * f (powBasis hθ k)
      = f (∑ k, (powBasis hθ).repr u k • powBasis hθ k) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = f u := by rw [(powBasis hθ).sum_repr]

/-- The regular representation is self-adjoint for the symmetric trace form. -/
theorem transpose_regular_mul_gram (x : P) :
    (regular hθ x).transpose * gram hθ = gram hθ * regular hθ x := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, regular,
    Algebra.leftMulMatrix_eq_repr_mul]
  have h1 := sum_repr_mul hθ
    ((Algebra.trace E P).comp (LinearMap.mulRight E (powBasis hθ j * weight E θ)))
    (x * powBasis hθ i)
  have h2 := sum_repr_mul hθ
    ((Algebra.trace E P).comp (LinearMap.mulRight E (powBasis hθ i * weight E θ)))
    (x * powBasis hθ j)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at h1 h2
  calc ∑ k, (powBasis hθ).repr (x * powBasis hθ i) k * gram hθ k j
      = Algebra.trace E P (x * powBasis hθ i * (powBasis hθ j * weight E θ)) := by
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [gram, mul_assoc]
    _ = Algebra.trace E P (x * powBasis hθ j * (powBasis hθ i * weight E θ)) := by
        congr 1
        ring
    _ = ∑ k, gram hθ i k * (powBasis hθ).repr (x * powBasis hθ j) k := by
        rw [← h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [gram_symm, gram, mul_assoc, mul_comm]

include hθ in
theorem gram_apply_of_lt [CharZero E] (i j : Fin (finrank E P))
    (h : (i : ℕ) + j < finrank E P) :
    gram hθ i j = if (i : ℕ) + j = finrank E P - 1 then 1 else 0 := by
  rw [gram, powBasis_apply, powBasis_apply, ← pow_add]
  exact trace_pow_mul_weight hθ h

theorem det_gram [CharZero E] :
    (gram hθ).det = (maxWittGram E (finrank E P)).det := by
  classical
  set J := maxWittGram E (finrank E P)
  have hJG : ∀ i j, (J * gram hθ) i j = gram hθ i.rev j := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [J, maxWittGram, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hupper : (J * gram hθ).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hlt := Fin.lt_def.1 hij
    have hi := i.isLt
    have hrev : (i.rev : ℕ) = finrank E P - (i + 1) := Fin.val_rev i
    rw [hJG, gram_apply_of_lt hθ _ _ (by omega)]
    have hne : (i.rev : ℕ) + j ≠ finrank E P - 1 := by omega
    simp only [hne, ↓reduceIte]
  have hdiag : (J * gram hθ).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    refine Finset.prod_eq_one fun i _ => ?_
    have hi := i.isLt
    have hrev : (i.rev : ℕ) = finrank E P - (i + 1) := Fin.val_rev i
    rw [hJG, gram_apply_of_lt hθ _ _ (by omega)]
    have heq : (i.rev : ℕ) + i = finrank E P - 1 := by omega
    simp only [heq, ↓reduceIte]
  have hJJ : J.det * J.det = 1 := by
    rw [← Matrix.det_mul, maxWittGram_sq, Matrix.det_one]
  calc (gram hθ).det = J.det * (J.det * (gram hθ).det) := by
        rw [← mul_assoc, hJJ, one_mul]
    _ = J.det := by rw [← Matrix.det_mul, hdiag, mul_one]

theorem det_gram_isUnit [CharZero E] : IsUnit (gram hθ).det := by
  rw [det_gram]
  refine IsUnit.of_mul_eq_one ((maxWittGram E (finrank E P)).det) ?_
  rw [← Matrix.det_mul, maxWittGram_sq, Matrix.det_one]

end Construction

include hσ in
/-- **A Hermitian trace form with the standard determinant.** Let `σ` be an involution of the
field `P ⊇ E` acting on `E` through an involutive automorphism `c ≠ 1`. In a basis of `P` over
`E`, there is an invertible Gram matrix `G`, Hermitian for the conjugate transpose, such that the
regular representation `ρ` of `P` intertwines `σ` with the adjoint involution `X ↦ G⁻¹ X^* G`,
and `det G` equals the determinant of the antidiagonal matrix `maxWittGram`. -/
theorem exists_traceForm (hcc : Function.Involutive c) (hc1 : c ≠ 1) :
    ∃ (G : (Matrix (Fin (finrank E P)) (Fin (finrank E P)) E)ˣ)
      (hG : matrixTranspose (involutionOfAlgEquiv c hcc) (finrank E P)
        (G : Matrix (Fin (finrank E P)) (Fin (finrank E P)) E) = G)
      (ρ : P →ₐ[E] Matrix (Fin (finrank E P)) (Fin (finrank E P)) E),
      Function.Injective ρ ∧
      (∀ x, ρ (σ x) =
        (matrixTranspose (involutionOfAlgEquiv c hcc) (finrank E P)).adjoint G hG (ρ x)) ∧
      (G : Matrix (Fin (finrank E P)) (Fin (finrank E P)) E).det =
        (maxWittGram E (finrank E P)).det := by
  obtain ⟨θ, hθσ, hθ⟩ := exists_fixed_generator c σ hσ hc1
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let G := Matrix.nonsingInvUnit (gram hθ) (det_gram_isUnit hθ)
  have hGv : (G : Matrix (Fin (finrank E P)) (Fin (finrank E P)) E) = gram hθ := rfl
  have hG : matrixTranspose (involutionOfAlgEquiv c hcc) (finrank E P)
      (G : Matrix (Fin (finrank E P)) (Fin (finrank E P)) E) = G := by
    rw [hGv]
    ext i j
    rw [matrixTranspose_apply, involutionOfAlgEquiv_apply, gram_symm]
    exact congrFun (congrFun (gram_map c σ hσ hθσ hθ) i) j
  refine ⟨G, hG, regular hθ, regular_injective hθ, fun x => ?_, ?_⟩
  · rw [AlgebraInvolution.adjoint_apply]
    have htr : matrixTranspose (involutionOfAlgEquiv c hcc) (finrank E P) (regular hθ x) =
        ((regular hθ x).transpose).map (c : E →+* E) := by
      ext i j
      rfl
    have key : (G : Matrix (Fin (finrank E P)) (Fin (finrank E P)) E) * regular hθ (σ x) =
        matrixTranspose (involutionOfAlgEquiv c hcc) (finrank E P) (regular hθ x) * G := by
      rw [htr, hGv, regular_sigma c σ hσ hθσ hθ]
      have h1 : (gram hθ).map (c : E →+* E) = gram hθ := gram_map c σ hσ hθσ hθ
      calc gram hθ * (regular hθ x).map c
          = (gram hθ).map (c : E →+* E) * (regular hθ x).map (c : E →+* E) := by rw [h1]; rfl
        _ = (gram hθ * regular hθ x).map (c : E →+* E) := (Matrix.map_mul).symm
        _ = ((regular hθ x).transpose * gram hθ).map (c : E →+* E) := by
            rw [transpose_regular_mul_gram]
        _ = ((regular hθ x).transpose).map (c : E →+* E) * gram hθ := by
            rw [Matrix.map_mul, h1]
    calc regular hθ (σ x)
        = (↑G⁻¹ : Matrix (Fin (finrank E P)) (Fin (finrank E P)) E) *
            ((G : Matrix (Fin (finrank E P)) (Fin (finrank E P)) E) * regular hθ (σ x)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [key, mul_assoc]
  · rw [hGv, det_gram]

end Langlands.CentralSimple.UnitaryTraceForm
