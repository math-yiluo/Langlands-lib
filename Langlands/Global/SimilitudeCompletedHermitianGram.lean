import Langlands.Global.SimilitudeCompletedHermitianInvolution
import Langlands.GroupScheme.Examples.HermitianMatrixGramRecognition
import Langlands.Shimura.Unitary.ProductIntegralMatrixAlgebraInner
import Langlands.Algebra.ProductLocalUnitNorm
import Langlands.Global.CompletionResidueAdic

noncomputable section

open MulOpposite Langlands.GroupScheme.SU3Root Langlands.GroupScheme.HermitianMatrix
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified
open scoped WithZero NumberField TensorProduct Langlands.Shimura.AlgebraInvolution
  Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.MatrixAlgebra

variable {R T : Type*} [CommRing R] [CommRing T] {n : ℕ}
local notation "M" K:max => Matrix (Fin n) (Fin n) K

private theorem mapMatrix_algebraMap (e : R ≃+* T) (x : R) :
    e.mapMatrix (algebraMap R (M R) x) = algebraMap T (M T) (e x) := by
  change (Matrix.scalar (Fin n) x).map e = Matrix.scalar (Fin n) (e x)
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.scalar_apply]

/-- Transport a matrix algebra automorphism through a coefficient isomorphism. -/
def transportMatrixAlgEquiv (e : R ≃+* T) (f : M R ≃ₐ[R] M R) : M T ≃ₐ[T] M T where
  __ := ((e.mapMatrix).symm.trans f.toRingEquiv).trans e.mapMatrix
  commutes' x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    change e.mapMatrix (f (e.mapMatrix.symm (algebraMap T (M T) (e y)))) = _
    rw [← mapMatrix_algebraMap, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

variable {J : Type*} {L Γ : J → Type*} [∀ j, Field (L j)]
  [∀ j, LinearOrderedCommGroupWithZero (Γ j)] (v : ∀ j, Valuation (L j) (Γ j))

set_option quotPrecheck false in
local notation "A" => (∀ j, L j)
set_option quotPrecheck false in
local notation "O" => (∀ j, (v j).valuationSubring)

/-- Descent of an integral conjugator along compatible coefficient identifications. -/
theorem exists_integral_conj_of_product_chart [Nonempty (Fin n)]
    (i : R →+* T) (e : T ≃+* A) (b : R ≃+* O)
    (he : ∀ x, e (i x) = productValuationInclusion v (b x))
    (f : M T ≃ₐ[T] M T)
    (hf : ∀ X : M T, (∀ a d, X a d ∈ Set.range i) → ∀ a d, f X a d ∈ Set.range i) :
    ∃ U : (M R)ˣ, ∀ X : M T,
      f X = i.mapMatrix (U : M R) * X * i.mapMatrix (↑U⁻¹ : M R) := by
  have hr (x : T) : x ∈ Set.range i ↔ ∀ j, v j (e x j) ≤ 1 := by
    constructor
    · rintro ⟨x, rfl⟩ j
      rw [he]
      exact (b x j).property
    · intro hx
      obtain ⟨y, hy⟩ := b.surjective (fun j => ⟨e x j, hx j⟩)
      refine ⟨y, e.injective ?_⟩
      rw [he, hy]
      rfl
  let g := transportMatrixAlgEquiv e f
  have hg (X : M T) : g (e.mapMatrix X) = e.mapMatrix (f X) := by
    change e.mapMatrix (f (e.mapMatrix.symm (e.mapMatrix X))) = _
    rw [RingEquiv.symm_apply_apply]
  have hgint (X : M A) (hX : ∀ a d j, v j (X a d j) ≤ 1) :
      ∀ a d j, v j (g X a d j) ≤ 1 := by
    obtain ⟨Y, rfl⟩ := (e.mapMatrix (m := Fin n)).surjective X
    rw [hg]
    exact fun a d => (hr _).mp (hf Y (fun a d => (hr _).mpr (hX a d)) a d)
  obtain ⟨V, hV⟩ := exists_integral_unit_conj_of_algEquiv_pi v g hgint
  let p : M O ≃+* M R := b.symm.mapMatrix
  have hp (X : M O) : e.mapMatrix (i.mapMatrix (p X)) =
      (productValuationInclusion v).mapMatrix X := by
    apply Matrix.ext
    intro a d
    change e (i (b.symm (X a d))) = _
    rw [he, RingEquiv.apply_symm_apply]
    rfl
  refine ⟨Units.map p.toMonoidHom V, fun X => (e.mapMatrix (m := Fin n)).injective ?_⟩
  change e.mapMatrix (f X) = e.mapMatrix (i.mapMatrix (p V) * X * i.mapMatrix (p ↑V⁻¹))
  rw [← hg, hV, map_mul, map_mul, hp, hp]

end Langlands.MatrixAlgebra

namespace Langlands.GroupScheme.HermitianMatrix

variable {R T : Type*} [CommRing R] [CommRing T] {n : ℕ}
local notation "M" K:max => Matrix (Fin n) (Fin n) K

private theorem conjugations_eq_of_map (i : R →+* T) (U V P Q : M R)
    (h : ∀ X : M R, U * X * V = P * X * Q) (Y : M T) :
    i.mapMatrix U * Y * i.mapMatrix V = i.mapMatrix P * Y * i.mapMatrix Q := by
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => rw [mul_add, add_mul, hX, hY, mul_add, add_mul]
  | h_std_basis a b t =>
    have hb := congrArg (i.mapMatrix (m := Fin n)) (h (Matrix.single a b 1))
    simp only [map_mul] at hb
    have h1 : i.mapMatrix (Matrix.single a b 1) = Matrix.single a b 1 := by
      change (Matrix.single a b 1).map i = _
      rw [Matrix.map_single, map_one]
    rw [h1] at hb
    rw [show Matrix.single a b t = t • Matrix.single a b (1 : T) by
          rw [Matrix.smul_single, smul_eq_mul, mul_one],
      mul_smul_comm, smul_mul_assoc, hb, mul_smul_comm, smul_mul_assoc]

/-- An integral conjugator for a generic adjoint gives an integral Hermitian
form if the coefficient ring admits the Artin unit construction. -/
theorem exists_integral_form_of_generic_conjugator [Nonempty (Fin n)]
    (c : RingInvolution R) (d : RingInvolution T) (i : R →+* T) (hi : Function.Injective i)
    (hc : ∀ a, i (c.bar a) = d.bar (i a))
    (hArtin : ∀ w : Rˣ, ∃ y : R, IsUnit (y + (w : R) * c.bar y))
    (ρ : M T → M T) (hρ : Function.Involutive ρ) (U : (M R)ˣ)
    (hU : ∀ X : M T, ρ X = i.mapMatrix (U : M R) * adjoint d X * i.mapMatrix (↑U⁻¹ : M R)) :
    ∃ H : Form c (Fin n), ∀ X : M T, ρ X =
      (↑(H.map i hc).gram⁻¹ : M T) * adjoint d X * ((H.map i hc).gram : M T) := by
  let r (X : M R) := (U : M R) * adjoint c X * (↑U⁻¹ : M R)
  have hr (X : M R) : i.mapMatrix (r X) = ρ (i.mapMatrix X) := by
    rw [hU]
    have had : adjoint d (i.mapMatrix X) = i.mapMatrix (adjoint c X) := adjoint_map i hc X
    unfold r
    rw [had, map_mul, map_mul]
  have hinv : Function.Involutive r := by
    intro X
    have hx : i.mapMatrix (r (r X)) = i.mapMatrix X := by rw [hr, hr, hρ]
    exact Matrix.ext fun a b => hi (congrArg (fun Y : M T => Y a b) hx)
  obtain ⟨H, hH⟩ := exists_hermitian_form_of_involutive_conjugate_adjoint c hArtin r hinv U
    (fun _ => rfl)
  refine ⟨H, fun X => ?_⟩
  rw [hU]
  apply conjugations_eq_of_map i (U : M R) (↑U⁻¹ : M R) (↑H.gram⁻¹ : M R) (H.gram : M R)
  intro Y
  have hy := hH (adjoint c Y)
  unfold r at hy
  rwa [adjoint_adjoint] at hy

theorem exists_artin_unit_of_product_chart {J : Type*} [Finite J] (P : J → Type*)
    [∀ j, CommRing (P j)] [∀ j, IsLocalRing (P j)]
    [∀ j, Finite (IsLocalRing.ResidueField (P j))]
    (b : R ≃+* (∀ j, P j)) (c : RingInvolution R) {τ : R} (hτ : IsUnit (τ - c.bar τ))
    (w : Rˣ) : ∃ y : R, IsUnit (y + (w : R) * c.bar y) := by
  let s := (b.symm.trans c.bar).trans b
  have hs (x : R) : s (b x) = b (c.bar x) := by
    change b (c.bar (b.symm (b x))) = _
    rw [RingEquiv.symm_apply_apply]
  have hs' : Function.Involutive s := by
    intro x
    obtain ⟨y, rfl⟩ := b.surjective x
    rw [hs, hs, c.bar_bar]
  have ht : IsUnit (b τ - s (b τ)) := by
    rw [hs, ← map_sub]
    exact hτ.map b
  obtain ⟨z, hz⟩ := Langlands.Algebra.exists_isUnit_add_mul_map_of_productLocal P s hs' ht
    (w.isUnit.map b)
  obtain ⟨y, rfl⟩ := b.surjective z
  rw [hs, ← map_mul, ← map_add] at hz
  exact ⟨y, (isUnit_map_iff b _).mp hz⟩

theorem adjointLinearEquiv_preserves_integrality (c : RingInvolution R) (d : RingInvolution T)
    (i : R →+* T) (hc : ∀ a, i (c.bar a) = d.bar (i a))
    (ρ : M T ≃+* (M T)ᵐᵒᵖ) (hρ)
    (hint : ∀ X : M T, (∀ a b, X a b ∈ Set.range i) → ∀ a b, unop (ρ X) a b ∈ Set.range i)
    (X : M T) (hX : ∀ a b, X a b ∈ Set.range i) :
    ∀ a b, adjointLinearEquiv d ρ hρ X a b ∈ Set.range i := by
  have he : adjointLinearEquiv d ρ hρ X = unop (ρ (adjoint d X)) := by
    rw [← adjointLinearEquiv_adjoint d ρ hρ, adjoint_adjoint]
  rw [he]
  apply hint
  intro a b
  obtain ⟨x, hx⟩ := hX b a
  exact ⟨c.bar x, (hc x).trans (congrArg d.bar hx)⟩

end Langlands.GroupScheme.HermitianMatrix

namespace Langlands.Shimura.AlgebraInvolution

local notation "Kv" v:max => FiniteCompletion ℚ v
local notation "O" v:max => adicCompletionIntegers ℚ v
local notation "S" v:max E:max => O v ⊗[𝓞 ℚ] (𝓞 E)
local notation "Lv" v:max E:max => (S v E) ⊗[O v] Kv v

private local instance (priority := high) (v : Global.FinitePlace ℚ) : Algebra ℚ (Kv v) :=
  instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  (σ : AlgebraInvolution ℚ B) {v : Global.FinitePlace ℚ} {n : ℕ}

private local instance (priority := high) : Algebra ℚ (RationalCenter B) :=
  DivisionRing.toRatAlgebra

local notation "M" T:max => Matrix (Fin n) (Fin n) T
variable (φ : PlaceCharts (RationalCenter B) B v n)
local notation "E₀" => RationalCenter B
local notation "C" => completedHermitianMatrixChart φ
local notation "hCoef" => completedHermitianCoefficientEquiv_involutive σ v
local notation "cK" => RingModel.tensorInvolution hCoef (CommAlgCat.of (O v) (Kv v))

/-- The completed involution expressed in the matrix chart. -/
def completedHermitianMatrixAntiEquiv : M (Lv v E₀) ≃+* (M (Lv v E₀))ᵐᵒᵖ where
  toFun X := op (C (σ.baseChange (Kv v) ((C).symm X)))
  invFun Y := C (σ.baseChange (Kv v) ((C).symm (unop Y)))
  left_inv X := by simp only [unop_op, RingEquiv.symm_apply_apply, apply_apply,
    RingEquiv.apply_symm_apply]
  right_inv Y := by simp only [RingEquiv.symm_apply_apply, apply_apply,
    RingEquiv.apply_symm_apply, op_unop]
  map_add' X Y := by simp only [map_add, op_add]
  map_mul' X Y := by
    change op (C (σ.baseChange (Kv v) ((C).symm (X * Y)))) = _
    erw [_root_.map_mul (C).symm X Y, apply_mul, _root_.map_mul (C), op_mul]

theorem completedHermitianMatrixAntiEquiv_involutive :
    Function.Involutive (fun X => unop (completedHermitianMatrixAntiEquiv σ φ X)) :=
  fun X => (completedHermitianMatrixAntiEquiv σ φ).symm_apply_apply X

theorem completedHermitianMatrixAntiEquiv_scalar (a : Lv v E₀) :
    completedHermitianMatrixAntiEquiv σ φ (Matrix.scalar (Fin n) a) =
      op (Matrix.scalar (Fin n) ((cK).bar a)) :=
  congrArg op (completedHermitianMatrixChart_involution_scalar σ φ a)

local notation "cO" => RingModel.coefficientInvolution hCoef
local notation "inc" => (Algebra.TensorProduct.includeLeftRingHom (R := O v) :
  S v E₀ →+* Lv v E₀)
local notation "Ord" => RingModel.matrixOrder (R := O v) («S» := S v E₀) (K := Kv v) C
local notation "ρ" => completedHermitianMatrixAntiEquiv σ φ

set_option maxHeartbeats 800000 in
/-- An involution preserving the completed matrix order is adjoint to an
integral Hermitian form whenever a unit centre difference is available. -/
theorem exists_completedHermitianGram [Nonempty (Fin n)]
    (hint : ∀ x ∈ Ord, σ.baseChange (Kv v) x ∈ Ord)
    {τ : S v (RationalCenter B)} (hτ : IsUnit (τ - completedHermitianCoefficientEquiv σ v τ)) :
    ∃ H : Form cO (Fin n), ∀ x : Kv v ⊗[ℚ] B,
      let Hₖ := RingModel.tensorForm hCoef H (CommAlgCat.of (O v) (Kv v))
      C (σ.baseChange (Kv v) x) = Hₖ.gram.inv * Langlands.GroupScheme.HermitianMatrix.adjoint cK (C x) * Hₖ.gram.val := by
  let J := FinitePlacesAbove (RationalCenter B) v
  let P (w : J) := ↥(w.1.adicCompletionIntegers E₀)
  let ν (w : J) : Valuation (w.1.adicCompletion E₀) ℤᵐ⁰ := Valued.v
  let e := IntegralTensor.genericFiberEquiv (L := E₀) v
  let b := (IntegralTensor.tensorEquiv (L := E₀) v).toRingEquiv
  have he (x : S v E₀) : e (inc x) = MatrixAlgebra.productValuationInclusion ν (b x) :=
    funext (IntegralTensor.genericFiberEquiv_includeLeft v x)
  have hi : Function.Injective inc := by
    intro x y h
    apply b.injective
    apply MatrixAlgebra.productValuationInclusion_injective ν
    rw [← he, ← he, h]
  have hρ (X : M (Lv v E₀)) (hX : ∀ a d, X a d ∈ Set.range inc) :
      ∀ a d, unop (ρ X) a d ∈ Set.range inc := by
    apply hint ((C).symm X)
    change ∀ a d, C ((C).symm X) a d ∈ Set.range inc
    rwa [RingEquiv.apply_symm_apply]
  have hc : ∀ a, inc ((cO).bar a) = (cK).bar (inc a) := fun _ => rfl
  have hs := completedHermitianMatrixAntiEquiv_scalar σ φ
  obtain ⟨U, hU⟩ := MatrixAlgebra.exists_integral_conj_of_product_chart ν inc e b he
    (adjointLinearEquiv cK ρ hs)
    (adjointLinearEquiv_preserves_integrality cO cK inc hc ρ hs hρ)
  have hconj (X : M (Lv v E₀)) : unop (ρ X) =
      (inc).mapMatrix (U : M (S v E₀)) * Langlands.GroupScheme.HermitianMatrix.adjoint cK X * (inc).mapMatrix (↑U⁻¹ : M (S v E₀)) :=
    (adjointLinearEquiv_adjoint cK ρ hs X).symm.trans (hU _)
  obtain ⟨H, hH⟩ := exists_integral_form_of_generic_conjugator cO cK inc hi hc
    (exists_artin_unit_of_product_chart P b cO hτ) (fun X => unop (ρ X))
    (completedHermitianMatrixAntiEquiv_involutive σ φ) U hconj
  refine ⟨H, fun x => ?_⟩
  have hx := hH (C x)
  change C (σ.baseChange (Kv v) ((C).symm (C x))) = _ at hx
  rw [RingEquiv.symm_apply_apply] at hx
  exact hx

end Langlands.Shimura.AlgebraInvolution
