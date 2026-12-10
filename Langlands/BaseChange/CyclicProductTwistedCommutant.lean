import Langlands.Shimura.Unitary.CentralExchangeTwisted
import Langlands.BaseChange.TwistedCharacter.SemisimpleSlice
import Langlands.Algebra.RestrictScalarsTrace

/-! # Twisted commutants in cyclic coordinates

Let `c : E ≃ₐ[F] L^{m+1}` be coordinates in which an automorphism `σ` of `E` shifts the
coordinates, `c(σ a)_i = c(a)_{i+1}` for `i < m`, and applies an automorphism `τ` of `L` at the
last coordinate, `c(σ a)_m = τ(c(a)_0)`. Let `Z ∈ M_n(E)` have invertible coordinate matrices
`z_i = c(Z)_i` with ordered product `ẑ = z_0 ⋯ z_m`. Then the zeroth coordinate is an
isomorphism of `F`-algebras from the twisted commutant `{X | Z σ(X) = X Z}` onto the fixed
algebra `{Y | ẑ τ(Y) ẑ⁻¹ = Y}`. The coordinates of `X` are the conjugates
`X_k = P_k⁻¹ X_0 P_k` by the partial products `P_k = z_0 ⋯ z_{k-1}`, so all coordinates have the
same trace and `Tr_{E/F}(tr X) = (m + 1) Tr_{L/F}(tr X_0)`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.Shimura

universe u₁ u₂ u₃

variable {F : Type u₁} [Field F] {E : Type u₂} [CommRing E] [Algebra F E]
  {L : Type u₃} [CommRing L] [Algebra F L] {m n : ℕ}
  (c : E ≃ₐ[F] (Fin (m + 1) → L))

local notation "MatE" => Matrix (Fin n) (Fin n) E
local notation "MatL" => Matrix (Fin n) (Fin n) L

/-- The `i`-th cyclic coordinate of a matrix: the `i`-th coordinate of `c`, entrywise. -/
def cyclicMatrixCoordinate (i : Fin (m + 1)) : MatE →ₐ[F] MatL :=
  ((Pi.evalAlgHom F (fun _ : Fin (m + 1) => L) i).comp c.toAlgHom).mapMatrix

@[simp]
theorem cyclicMatrixCoordinate_apply (i : Fin (m + 1)) (X : MatE) (a b : Fin n) :
    cyclicMatrixCoordinate c i X a b = c (X a b) i := rfl

/-- A matrix is determined by its cyclic coordinates. -/
theorem matrix_ext_cyclicMatrixCoordinate {X Y : MatE}
    (h : ∀ i, cyclicMatrixCoordinate c i X = cyclicMatrixCoordinate c i Y) : X = Y := by
  ext a b
  apply c.injective
  funext i
  exact congrFun (congrFun (h i) a) b

/-- The partial ordered products `z_0 ⋯ z_{k-1}`. -/
def cyclicPartialProduct (zc : Fin (m + 1) → GeneralLinear n L) (k : ℕ) : GeneralLinear n L :=
  ((List.ofFn zc).take k).prod

theorem cyclicPartialProduct_zero (zc : Fin (m + 1) → GeneralLinear n L) :
    cyclicPartialProduct zc 0 = 1 := by
  simp [cyclicPartialProduct]

theorem cyclicPartialProduct_succ (zc : Fin (m + 1) → GeneralLinear n L) (k : Fin (m + 1)) :
    cyclicPartialProduct zc ((k : ℕ) + 1) = cyclicPartialProduct zc k * zc k := by
  unfold cyclicPartialProduct
  rw [List.prod_take_succ _ _ (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn]

theorem cyclicPartialProduct_last (zc : Fin (m + 1) → GeneralLinear n L) :
    cyclicPartialProduct zc (m + 1) = (List.ofFn zc).prod := by
  unfold cyclicPartialProduct
  rw [List.take_of_length_le (by simp)]

/-- The full ordered product is the last partial product times the last coordinate. -/
theorem prod_ofFn_eq_cyclicPartialProduct_mul (zc : Fin (m + 1) → GeneralLinear n L) :
    (List.ofFn zc).prod = cyclicPartialProduct zc (Fin.last m) * zc (Fin.last m) := by
  rw [← cyclicPartialProduct_succ, Fin.val_last, cyclicPartialProduct_last]

variable {σ : E ≃ₐ[F] E} {τ : L ≃ₐ[F] L}
  (hshift : ∀ (a : E) (i : Fin m), c (σ a) i.castSucc = c a i.succ)
  (hwrap : ∀ a : E, c (σ a) (Fin.last m) = τ (c a 0))

include hshift in
theorem cyclicMatrixCoordinate_mapMatrix_castSucc (X : MatE) (i : Fin m) :
    cyclicMatrixCoordinate c i.castSucc (σ.mapMatrix X) = cyclicMatrixCoordinate c i.succ X := by
  ext a b
  exact hshift (X a b) i

include hwrap in
theorem cyclicMatrixCoordinate_mapMatrix_last (X : MatE) :
    cyclicMatrixCoordinate c (Fin.last m) (σ.mapMatrix X) =
      τ.mapMatrix (cyclicMatrixCoordinate c 0 X) := by
  ext a b
  exact hwrap (X a b)

variable {Z : Matrix (Fin n) (Fin n) E} {zc : Fin (m + 1) → GeneralLinear n L}
  (hzc : ∀ i, (zc i : Matrix (Fin n) (Fin n) L) = cyclicMatrixCoordinate c i Z)

include hshift hzc in
/-- On the twisted commutant the coordinates are the conjugates of the zeroth coordinate by the
partial products. -/
theorem cyclicMatrixCoordinate_eq_conj {X : MatE} (hX : Z * σ.mapMatrix X = X * Z)
    (k : Fin (m + 1)) :
    cyclicMatrixCoordinate c k X =
      (((cyclicPartialProduct zc k)⁻¹ : GeneralLinear n L) : MatL) *
        cyclicMatrixCoordinate c 0 X * (cyclicPartialProduct zc k : MatL) := by
  induction k using Fin.induction with
  | zero => simp [cyclicPartialProduct_zero]
  | succ i ih =>
    have h := congrArg (cyclicMatrixCoordinate c i.castSucc) hX
    rw [map_mul, map_mul, cyclicMatrixCoordinate_mapMatrix_castSucc c hshift, ← hzc] at h
    have h' : cyclicMatrixCoordinate c i.succ X =
        (((zc i.castSucc)⁻¹ : GeneralLinear n L) : MatL) *
          (cyclicMatrixCoordinate c i.castSucc X * (zc i.castSucc : MatL)) :=
      (Units.eq_inv_mul_iff_mul_eq _).mpr h
    have hP : cyclicPartialProduct zc ((i.succ : Fin (m + 1)) : ℕ) =
        cyclicPartialProduct zc (i.castSucc : Fin (m + 1)) * zc i.castSucc := by
      rw [← cyclicPartialProduct_succ]
      rfl
    rw [h', ih, hP, mul_inv_rev]
    simp only [Units.val_mul, mul_assoc]

include hshift hwrap hzc in
/-- The zeroth coordinate of an element of the twisted commutant lies in the fixed algebra of
the ordered product. -/
theorem cyclicMatrixCoordinate_zero_mem {X : MatE} (hX : Z * σ.mapMatrix X = X * Z) :
    cyclicMatrixCoordinate c 0 X ∈
      adjointFixedAlgebra (twistedAdjointAlgEquiv τ (List.ofFn zc).prod) := by
  have hlast := congrArg (cyclicMatrixCoordinate c (Fin.last m)) hX
  rw [map_mul, map_mul, cyclicMatrixCoordinate_mapMatrix_last c hwrap, ← hzc,
    cyclicMatrixCoordinate_eq_conj c hshift hzc hX (Fin.last m)] at hlast
  change twistedMatrixConj τ _ _ = AlgHom.id F _ _
  rw [AlgHom.id_apply, twistedMatrixConj_apply, Units.mul_inv_eq_iff_eq_mul,
    prod_ofFn_eq_cyclicPartialProduct_mul, Units.val_mul, mul_assoc, hlast]
  simp only [← mul_assoc, Units.mul_inv, one_mul]

include hshift hwrap hzc in
theorem cyclicMatrixCoordinate_zero_mem_of_mem (X : twistedCentralizerSubalgebra σ.mapMatrix Z) :
    cyclicMatrixCoordinate c 0 (X : MatE) ∈
      adjointFixedAlgebra (twistedAdjointAlgEquiv τ (List.ofFn zc).prod) :=
  cyclicMatrixCoordinate_zero_mem c hshift hwrap hzc X.2

/-- The zeroth cyclic coordinate as an algebra map from the twisted commutant to the fixed
algebra of the ordered product. -/
def twistedCommutantFirstCoordinate :
    twistedCentralizerSubalgebra σ.mapMatrix Z →ₐ[F]
      adjointFixedAlgebra (twistedAdjointAlgEquiv τ (List.ofFn zc).prod) :=
  { toFun := fun X => ⟨cyclicMatrixCoordinate c 0 (X : MatE),
      cyclicMatrixCoordinate_zero_mem_of_mem c hshift hwrap hzc X⟩
    map_one' := Subtype.ext (map_one (cyclicMatrixCoordinate c 0))
    map_mul' := fun X Y => Subtype.ext (map_mul (cyclicMatrixCoordinate c 0) (X : MatE) Y)
    map_zero' := Subtype.ext (map_zero (cyclicMatrixCoordinate c 0))
    map_add' := fun X Y => Subtype.ext (map_add (cyclicMatrixCoordinate c 0) (X : MatE) Y)
    commutes' := fun r => Subtype.ext (AlgHom.commutes (cyclicMatrixCoordinate c 0) r) }

theorem twistedCommutantFirstCoordinate_apply
    (X : twistedCentralizerSubalgebra (σ.mapMatrix : MatE ≃ₐ[F] MatE) Z) :
    (twistedCommutantFirstCoordinate c hshift hwrap hzc X).1 =
      cyclicMatrixCoordinate c 0 (X : MatE) := by
  unfold twistedCommutantFirstCoordinate
  rfl

/-- The matrix with coordinates `P_k⁻¹ Y P_k`. -/
def cyclicCoordinatePreimage (zc : Fin (m + 1) → GeneralLinear n L) (Y : MatL) : MatE :=
  Matrix.of fun a b => c.symm fun k =>
    ((((cyclicPartialProduct zc k)⁻¹ : GeneralLinear n L) : MatL) * Y *
      (cyclicPartialProduct zc k : MatL)) a b

theorem cyclicMatrixCoordinate_cyclicCoordinatePreimage (Y : MatL) (k : Fin (m + 1)) :
    cyclicMatrixCoordinate c k (cyclicCoordinatePreimage c zc Y) =
      (((cyclicPartialProduct zc k)⁻¹ : GeneralLinear n L) : MatL) * Y *
        (cyclicPartialProduct zc k : MatL) := by
  ext a b
  simp [cyclicCoordinatePreimage]

include hshift hwrap hzc in
theorem cyclicCoordinatePreimage_mem {Y : MatL}
    (hY : Y ∈ adjointFixedAlgebra (twistedAdjointAlgEquiv τ (List.ofFn zc).prod)) :
    Z * σ.mapMatrix (cyclicCoordinatePreimage c zc Y) = cyclicCoordinatePreimage c zc Y * Z := by
  have hY' : twistedMatrixConj τ (List.ofFn zc).prod Y = Y := hY
  rw [twistedMatrixConj_apply, Units.mul_inv_eq_iff_eq_mul] at hY'
  apply matrix_ext_cyclicMatrixCoordinate c
  intro k
  rw [map_mul, map_mul, ← hzc]
  induction k using Fin.lastCases with
  | last =>
    rw [cyclicMatrixCoordinate_mapMatrix_last c hwrap,
      cyclicMatrixCoordinate_cyclicCoordinatePreimage, cyclicMatrixCoordinate_cyclicCoordinatePreimage]
    rw [prod_ofFn_eq_cyclicPartialProduct_mul, Units.val_mul] at hY'
    simp only [Fin.val_zero, cyclicPartialProduct_zero, inv_one, Units.val_one, one_mul, mul_one]
    simp only [mul_assoc]
    rw [← hY']
    simp only [← mul_assoc, Units.inv_mul, one_mul]
  | cast i =>
    rw [cyclicMatrixCoordinate_mapMatrix_castSucc c hshift,
      cyclicMatrixCoordinate_cyclicCoordinatePreimage, cyclicMatrixCoordinate_cyclicCoordinatePreimage]
    have hP : cyclicPartialProduct zc ((i.succ : Fin (m + 1)) : ℕ) =
        cyclicPartialProduct zc (i.castSucc : Fin (m + 1)) * zc i.castSucc := by
      rw [← cyclicPartialProduct_succ]
      rfl
    rw [hP, mul_inv_rev]
    simp only [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]

include hshift hwrap hzc in
theorem twistedCommutantFirstCoordinate_bijective :
    Function.Bijective (twistedCommutantFirstCoordinate c hshift hwrap hzc) := by
  refine ⟨fun X X' h => ?_, fun Y => ?_⟩
  · have h0 : cyclicMatrixCoordinate c 0 (X : MatE) = cyclicMatrixCoordinate c 0 (X' : MatE) :=
      congrArg Subtype.val h
    apply Subtype.ext
    apply matrix_ext_cyclicMatrixCoordinate c
    intro k
    rw [cyclicMatrixCoordinate_eq_conj c hshift hzc X.2, cyclicMatrixCoordinate_eq_conj c hshift hzc X'.2,
      h0]
  · refine ⟨⟨cyclicCoordinatePreimage c zc Y, cyclicCoordinatePreimage_mem c hshift hwrap hzc Y.2⟩, ?_⟩
    apply Subtype.ext
    rw [twistedCommutantFirstCoordinate_apply, cyclicMatrixCoordinate_cyclicCoordinatePreimage]
    simp [cyclicPartialProduct_zero]

/-- **The twisted commutant in cyclic coordinates.** The zeroth cyclic coordinate is an
isomorphism of `F`-algebras from the twisted commutant `{X | Z σ(X) = X Z}` onto the fixed
algebra of the ordered product `ẑ = z_0 ⋯ z_m` of the coordinate matrices of `Z`. -/
def twistedCommutantFirstCoordinateEquiv :
    twistedCentralizerSubalgebra σ.mapMatrix Z ≃ₐ[F]
      adjointFixedAlgebra (twistedAdjointAlgEquiv τ (List.ofFn zc).prod) :=
  AlgEquiv.ofBijective (twistedCommutantFirstCoordinate c hshift hwrap hzc)
    (twistedCommutantFirstCoordinate_bijective c hshift hwrap hzc)

theorem twistedCommutantFirstCoordinateEquiv_apply
    (X : twistedCentralizerSubalgebra (σ.mapMatrix : MatE ≃ₐ[F] MatE) Z) :
    (twistedCommutantFirstCoordinateEquiv c hshift hwrap hzc X).1 =
      cyclicMatrixCoordinate c 0 (X : MatE) := by
  rw [twistedCommutantFirstCoordinateEquiv, AlgEquiv.ofBijective_apply,
    twistedCommutantFirstCoordinate_apply]

include hshift hzc in
/-- All cyclic coordinates of an element of the twisted commutant have the same trace. -/
theorem trace_cyclicMatrixCoordinate_eq {X : MatE} (hX : Z * σ.mapMatrix X = X * Z)
    (k : Fin (m + 1)) :
    (cyclicMatrixCoordinate c k X).trace = (cyclicMatrixCoordinate c 0 X).trace := by
  rw [cyclicMatrixCoordinate_eq_conj c hshift hzc hX k, Matrix.trace_mul_cycle, Units.mul_inv,
    one_mul]

include hshift hzc in
/-- On the twisted commutant, `Tr_{E/F}(tr X) = (m + 1) Tr_{L/F}(tr X_0)`. -/
theorem algebraTrace_trace_eq_of_twistedCommutant [Module.Free F L] [Module.Finite F L]
    {X : MatE} (hX : Z * σ.mapMatrix X = X * Z) :
    Algebra.trace F E X.trace =
      ((m + 1 : ℕ) : F) * Algebra.trace F L (cyclicMatrixCoordinate c 0 X).trace := by
  rw [← Algebra.trace_eq_of_algEquiv c, Langlands.Algebra.RestrictScalarsTrace.algebraTrace_pi]
  have hk (k : Fin (m + 1)) : c X.trace k = (cyclicMatrixCoordinate c k X).trace := by
    simp [Matrix.trace, map_sum]
  simp_rw [hk, trace_cyclicMatrixCoordinate_eq c hshift hzc hX]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Langlands.BaseChange
