import Langlands.BaseChange.Unitary.SimilitudeFieldCompletedTopology
import Langlands.BaseChange.Unitary.SimilitudeScalarTwist
import Langlands.BaseChange.Unitary.LangCyclicShift
import Langlands.BaseChange.Unitary.SimilitudeSatake
import Batteries.Tactic.OpenPrivate

open private adjoint_apply from Langlands.BaseChange.Unitary.SimilitudeSatake

/-! # Completed coordinates of unitary similitudes in the quadratic field case -/

noncomputable section

set_option autoImplicit false

open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section RevTranspose

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Transpose across the antidiagonal: the `(i, j)` entry is the `(n-1-j, n-1-i)` entry. -/
def revTranspose (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => A j.rev i.rev

omit [CommRing R] in
@[simp] theorem revTranspose_apply (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    revTranspose A i j = A j.rev i.rev := rfl

omit [CommRing R] in
@[simp] theorem revTranspose_revTranspose (A : Matrix (Fin n) (Fin n) R) :
    revTranspose (revTranspose A) = A := by
  ext i j
  simp

theorem revTranspose_mul (A B : Matrix (Fin n) (Fin n) R) :
    revTranspose (A * B) = revTranspose B * revTranspose A := by
  ext i j
  simp only [revTranspose_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [Fin.revPerm_apply]
    exact mul_comm _ _

@[simp] theorem revTranspose_one : revTranspose (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [revTranspose_apply, Matrix.one_apply, Fin.rev_inj, eq_comm]

theorem revTranspose_smul (c : R) (A : Matrix (Fin n) (Fin n) R) :
    revTranspose (c • A) = c • revTranspose A := by
  ext i j
  simp

theorem revTranspose_mapMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    revTranspose (f.mapMatrix A) = f.mapMatrix (revTranspose A) := by
  ext i j
  simp

theorem mapMatrix_smul {S : Type*} [CommRing S] (f : R →+* S) (c : R)
    (A : Matrix (Fin n) (Fin n) R) : f.mapMatrix (c • A) = f c • f.mapMatrix A := by
  ext i j
  simp

/-- The antidiagonal permutation matrix. -/
def antidiagonalMatrix : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.rev = j then 1 else 0

theorem antidiagonalMatrix_mul (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((antidiagonalMatrix : Matrix (Fin n) (Fin n) R) * A) i j = A i.rev j := by
  simp [antidiagonalMatrix, Matrix.mul_apply, ite_mul]

theorem mul_antidiagonalMatrix (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * (antidiagonalMatrix : Matrix (Fin n) (Fin n) R)) i j = A i j.rev := by
  simp [antidiagonalMatrix, Matrix.mul_apply, mul_ite, Fin.rev_eq_iff]

theorem antidiagonalMatrix_mul_self :
    (antidiagonalMatrix * antidiagonalMatrix : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rw [antidiagonalMatrix_mul]
  simp [antidiagonalMatrix, Matrix.one_apply]

theorem antidiagonalMatrix_mul_transpose_mul (A : Matrix (Fin n) (Fin n) R) :
    antidiagonalMatrix * A.transpose * antidiagonalMatrix = revTranspose A := by
  ext i j
  rw [mul_antidiagonalMatrix, antidiagonalMatrix_mul]
  rfl

theorem mapMatrix_antidiagonalMatrix {S : Type*} [CommRing S] (f : R →+* S) :
    f.mapMatrix (antidiagonalMatrix : Matrix (Fin n) (Fin n) R) = antidiagonalMatrix := by
  ext i j
  simp [antidiagonalMatrix, apply_ite f]

variable (R n) in
/-- The antidiagonal permutation matrix as an invertible matrix; it is its own inverse. -/
def antidiagonalUnit : GL (Fin n) R :=
  ⟨antidiagonalMatrix, antidiagonalMatrix, antidiagonalMatrix_mul_self,
    antidiagonalMatrix_mul_self⟩

theorem scalar_val_mul (u : Rˣ) (A : Matrix (Fin n) (Fin n) R) :
    ((Matrix.GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * A =
      (u : R) • A := by
  change Matrix.scalar (Fin n) (u : R) * A = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]

theorem conj_antidiagonalUnit_inverseTranspose_val (g : GL (Fin n) R) :
    (((MulAut.conj (antidiagonalUnit R n) * inverseTransposeAut : MulAut (GL (Fin n) R)) g :
        GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) = revTranspose ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  rw [MulAut.mul_apply, MulAut.conj_apply, Units.val_mul, Units.val_mul]
  exact antidiagonalMatrix_mul_transpose_mul _

end RevTranspose

section CompletedFrobenius

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- Frobenius of the unitary similitude group of the antidiagonal Hermitian form, on completed
points in split form. -/
abbrev antidiagonalSimilitudeFrobenius : MulAut (CompletedSimilitudeAmbient F n) :=
  completedSimilitudeFrobenius F n (antidiagonalUnit (Integers F) n)

/-- The matrix of a completed point together with the matrix that the similitude relation
predicts for its conjugate. -/
def similitudePair (x : CompletedSimilitudeAmbient F n) :
    Matrix (Fin n) (Fin n) (FractionRing (Integers F)) ×
      Matrix (Fin n) (Fin n) (FractionRing (Integers F)) :=
  (((x.1 : CompletedGL F n) : Matrix (Fin n) (Fin n) (FractionRing (Integers F))),
    ((x.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) •
      revTranspose ((x.1⁻¹ : CompletedGL F n) : Matrix (Fin n) (Fin n) (FractionRing (Integers F))))

theorem completedGLIntegralMap_antidiagonalUnit :
    completedGLIntegralMap F n (antidiagonalUnit (Integers F) n) =
      antidiagonalUnit (FractionRing (Integers F)) n :=
  Units.ext (mapMatrix_antidiagonalMatrix _)

theorem antidiagonalSimilitudeFrobenius_fst (x : CompletedSimilitudeAmbient F n) :
    (((antidiagonalSimilitudeFrobenius F n x).1 : CompletedGL F n) :
        Matrix (Fin n) (Fin n) (FractionRing (Integers F))) =
      fractionArithmeticFrobenius F ((x.2 : (FractionRing (Integers F))ˣ) :
          FractionRing (Integers F)) •
        revTranspose ((fractionArithmeticFrobenius F).toRingHom.mapMatrix
          ((x.1⁻¹ : CompletedGL F n) : Matrix (Fin n) (Fin n) (FractionRing (Integers F)))) := by
  rw [antidiagonalSimilitudeFrobenius, completedSimilitudeFrobenius,
    completedGLIntegralMap_antidiagonalUnit, hermitianSimilitudeAut, scalarTwistAut_apply]
  dsimp only
  rw [MulAut.mul_apply, Units.val_mul, conj_antidiagonalUnit_inverseTranspose_val,
    scalar_val_mul, ← map_inv]
  rfl

theorem antidiagonalSimilitudeFrobenius_snd (x : CompletedSimilitudeAmbient F n) :
    (((antidiagonalSimilitudeFrobenius F n x).2 : (FractionRing (Integers F))ˣ) :
        FractionRing (Integers F)) =
      fractionArithmeticFrobenius F ((x.2 : (FractionRing (Integers F))ˣ) :
        FractionRing (Integers F)) := rfl

/-- Frobenius on completed points becomes, on similitude pairs, entrywise Frobenius followed by
exchange of the two matrices. -/
theorem similitudePair_antidiagonalSimilitudeFrobenius (x : CompletedSimilitudeAmbient F n) :
    similitudePair F n (antidiagonalSimilitudeFrobenius F n x) =
      ((fractionArithmeticFrobenius F).toRingHom.mapMatrix (similitudePair F n x).2,
        (fractionArithmeticFrobenius F).toRingHom.mapMatrix (similitudePair F n x).1) := by
  let c : (FractionRing (Integers F))ˣ := (antidiagonalSimilitudeFrobenius F n x).2
  have hc : ((c : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) =
      fractionArithmeticFrobenius F
        ((x.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) := rfl
  have hfst := antidiagonalSimilitudeFrobenius_fst F n x
  have hinv : (((antidiagonalSimilitudeFrobenius F n x).1⁻¹ : CompletedGL F n) :
      Matrix (Fin n) (Fin n) (FractionRing (Integers F))) =
      ((c⁻¹ : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) •
        revTranspose ((fractionArithmeticFrobenius F).toRingHom.mapMatrix ((x.1 : CompletedGL F n) :
          Matrix (Fin n) (Fin n) (FractionRing (Integers F)))) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hfst, ← hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
      ← revTranspose_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
      revTranspose_one]
  refine Prod.ext ?_ ?_
  · change _ = (fractionArithmeticFrobenius F).toRingHom.mapMatrix
      (((x.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) • _)
    rw [mapMatrix_smul, ← revTranspose_mapMatrix]
    exact hfst
  · change (c : FractionRing (Integers F)) • revTranspose _ = _
    rw [hinv, revTranspose_smul, revTranspose_revTranspose, smul_smul, Units.mul_inv, one_smul]
    rfl

/-- Iterates of the exchanged Frobenius on the entries of similitude pairs are the powers of
Frobenius on completed points. -/
theorem pairFrobenius_iterate_similitudePair (m : ℕ) (x : CompletedSimilitudeAmbient F n)
    (i l : Fin n) :
    (pairFrobenius F)^[m] ((similitudePair F n x).1 i l, (similitudePair F n x).2 i l) =
      ((similitudePair F n ((antidiagonalSimilitudeFrobenius F n ^ m) x)).1 i l,
        (similitudePair F n ((antidiagonalSimilitudeFrobenius F n ^ m) x)).2 i l) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h : pairFrobenius F ((similitudePair F n x).1 i l, (similitudePair F n x).2 i l) =
        ((similitudePair F n (antidiagonalSimilitudeFrobenius F n x)).1 i l,
          (similitudePair F n (antidiagonalSimilitudeFrobenius F n x)).2 i l) := by
      rw [similitudePair_antidiagonalSimilitudeFrobenius]
      rfl
    rw [h, ih, pow_succ, MulAut.mul_apply]

/-- Similitude pairs are multiplicative in both entries. -/
theorem similitudePair_mul (y y' : CompletedSimilitudeAmbient F n) :
    similitudePair F n (y * y' : CompletedSimilitudeAmbient F n) =
      similitudePair F n y * similitudePair F n y' := by
  refine Prod.ext ?_ ?_
  · simp only [similitudePair, Prod.fst_mul, Units.val_mul]
  · simp only [similitudePair, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, Units.val_mul,
      revTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    exact mul_comm _ _

theorem similitudePair_one : similitudePair F n (1 : CompletedSimilitudeAmbient F n) = 1 := by
  simp only [similitudePair, inv_one, Units.val_one,
    revTranspose_one, one_smul, Prod.one_eq_mk]

/-- The two matrices of a similitude pair satisfy the similitude relation with the recorded
unit as multiplier. -/
theorem similitudePair_relation (y : CompletedSimilitudeAmbient F n) :
    (similitudePair F n y).1 * revTranspose (similitudePair F n y).2 =
        ((y.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) • 1 ∧
      (similitudePair F n y).2 * revTranspose (similitudePair F n y).1 =
        ((y.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) • 1 := by
  simp only [similitudePair]
  constructor
  · rw [revTranspose_smul, revTranspose_revTranspose, Matrix.mul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  · rw [Matrix.smul_mul, ← revTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      revTranspose_one]

theorem antidiagonalSimilitudeFrobenius_pow_snd (m : ℕ) (x : CompletedSimilitudeAmbient F n) :
    ((((antidiagonalSimilitudeFrobenius F n ^ m) x).2 : (FractionRing (Integers F))ˣ) :
        FractionRing (Integers F)) =
      (fractionArithmeticFrobenius F ^ m) ((x.2 : (FractionRing (Integers F))ˣ) :
        FractionRing (Integers F)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply, antidiagonalSimilitudeFrobenius_snd, ih, pow_succ',
      RingAut.mul_apply]

theorem pairFrobenius_iterate_diag (m : ℕ) (a : FractionRing (Integers F)) :
    (pairFrobenius F)^[m] (a, a) =
      ((fractionArithmeticFrobenius F ^ m) a, (fractionArithmeticFrobenius F ^ m) a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', RingAut.mul_apply]
    rfl

/-- The multiplier of a point fixed by a power of Frobenius gives a pair fixed by the same
iterate of the exchanged Frobenius. -/
theorem pairFrobenius_iterate_units_fixed (m : ℕ) (y : CompletedSimilitudeAmbient F n)
    (hy : (antidiagonalSimilitudeFrobenius F n ^ m) y = y) :
    (pairFrobenius F)^[m] (((y.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)),
      ((y.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F))) =
      (((y.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)),
        ((y.2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F))) := by
  rw [pairFrobenius_iterate_diag, ← antidiagonalSimilitudeFrobenius_pow_snd, hy]

end CompletedFrobenius

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- In coefficient coordinates the adjoint conjugates every entry and transposes across the
antidiagonal. -/
theorem matrixCoordinates_symm_adjoint (x : C.unitary.R) :
    C.unitary.matrixCoordinates.symm (C.adjoint x) =
      revTranspose (C.unitary.coefficientConjugation.toRingHom.mapMatrix
        (C.unitary.matrixCoordinates.symm x)) := by
  ext i j w
  exact adjoint_apply C x w i j

/-- For a similitude `g` with multiplier `ν`, the entrywise conjugate of `g` is `ν` times the
antidiagonal transpose of `g⁻¹`. -/
theorem matrixCoordinates_symm_algebraMap (s : S) :
    C.unitary.matrixCoordinates.symm (algebraMap S C.unitary.R s) = C.scalar s • 1 := by
  ext i j w
  change C.scalarMatrix _ w i j = _
  rw [C.scalarMatrix_apply]
  by_cases hij : i = j <;> simp [hij]

theorem coefficientConjugation_matrixUnit (g : C.G) :
    C.unitary.coefficientConjugation.toRingHom.mapMatrix
        (C.unitary.matrixCoordinates.symm (C.matrixUnit g : C.unitary.R)) =
      C.scalar (C.multiplier g : S) •
        revTranspose (C.unitary.matrixCoordinates.symm
          (((C.matrixUnit g)⁻¹ : C.H) : C.unitary.R)) := by
  have hrel : (C.matrixUnit g : C.unitary.R) * C.adjoint (C.matrixUnit g : C.unitary.R) =
      algebraMap S C.unitary.R (C.multiplier g : S) :=
    (C.adjoint.mem_similitudes_iff g.val).mp g.property
  have h1 : C.unitary.matrixCoordinates.symm (C.matrixUnit g : C.unitary.R) *
      revTranspose (C.unitary.coefficientConjugation.toRingHom.mapMatrix
        (C.unitary.matrixCoordinates.symm (C.matrixUnit g : C.unitary.R))) =
      C.scalar (C.multiplier g : S) • 1 := by
    rw [← matrixCoordinates_symm_adjoint, ← map_mul, hrel, matrixCoordinates_symm_algebraMap]
  have hXi : C.unitary.matrixCoordinates.symm (((C.matrixUnit g)⁻¹ : C.H) : C.unitary.R) *
      C.unitary.matrixCoordinates.symm (C.matrixUnit g : C.unitary.R) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 : revTranspose (C.unitary.coefficientConjugation.toRingHom.mapMatrix
      (C.unitary.matrixCoordinates.symm (C.matrixUnit g : C.unitary.R))) =
      C.scalar (C.multiplier g : S) •
        C.unitary.matrixCoordinates.symm (((C.matrixUnit g)⁻¹ : C.H) : C.unitary.R) := by
    rw [← one_mul (revTranspose _), ← hXi, mul_assoc, h1, Matrix.mul_smul, mul_one]
  rw [← revTranspose_revTranspose (C.unitary.coefficientConjugation.toRingHom.mapMatrix _), h2,
    revTranspose_smul]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {D : UnramifiedSimilitudeDatum F n}

theorem action_pow_multiplier [NeZero n] (m : ℕ) (g : D.upper.G) :
    ((D.upper.multiplier ((D.action ^ m) g) : D.extension.Lˣ) : D.extension.L) =
      (D.generator ^ m) (D.upper.multiplier g : D.extension.L) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply, D.action_multiplier, Units.coe_map, pow_succ',
      AlgEquiv.mul_apply, ← ih]
    rfl

theorem entry_action_pow [NeZero n] (m : ℕ) (g : D.upper.G) (i l : Fin n) :
    (fun w => (D.upper.matrixUnit ((D.action ^ m) g) : D.upper.unitary.R) w i l) =
      (D.coefficientAction ^ m) (fun w => (D.upper.matrixUnit g : D.upper.unitary.R) w i l) := by
  funext w
  rw [D.action_pow_matrixUnit]
  exact D.ambientAction_pow_apply m _ w i l

theorem conj_mapMatrix_conj (X : Matrix (Fin n) (Fin n) D.upper.M) :
    D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix
      (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix X) = X := by
  ext i l w
  exact D.upper.unitary.c_involutive (X i l) w

namespace FieldCompletedCoordinates

variable (P : D.FieldCompletedCoordinates)

/-- Entrywise completed coordinates of elements of the extended matrix algebra. -/
def matrixCoord (r : Fin (P.k + 1)) :
    D.upper.unitary.R →+* Matrix (Fin n) (Fin n) (FractionRing (Integers F)) :=
  (P.coord r).mapMatrix.comp D.upper.unitary.matrixCoordinates.symm.toRingHom

/-- Entrywise completed coordinates of a matrix and of its entrywise conjugate. -/
def matrixPair (r : Fin (P.k + 1)) :
    Matrix (Fin n) (Fin n) D.upper.M →+*
      Matrix (Fin n) (Fin n) (FractionRing (Integers F)) ×
        Matrix (Fin n) (Fin n) (FractionRing (Integers F)) :=
  (P.coord r).mapMatrix.prod
    ((P.coord r).mapMatrix.comp D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix)

theorem matrixPair_injective {X Y : Matrix (Fin n) (Fin n) D.upper.M}
    (h : ∀ r, P.matrixPair r X = P.matrixPair r Y) : X = Y := by
  refine Matrix.ext fun i l => ?_
  apply P.pairMap_injective
  funext r
  exact Prod.ext (congrFun (congrFun (congrArg Prod.fst (h r)) i) l)
    (congrFun (congrFun (congrArg Prod.snd (h r)) i) l)

theorem matrixPair_mul_revTranspose (r : Fin (P.k + 1)) (X : Matrix (Fin n) (Fin n) D.upper.M) :
    P.matrixPair r
        (X * revTranspose (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix X)) =
      ((P.matrixPair r X).1 * revTranspose (P.matrixPair r X).2,
        (P.matrixPair r X).2 * revTranspose (P.matrixPair r X).1) := by
  refine Prod.ext ?_ ?_
  · change (P.coord r).mapMatrix
        (X * revTranspose (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix X)) =
      (P.coord r).mapMatrix X * revTranspose ((P.coord r).mapMatrix
        (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix X))
    rw [map_mul, ← revTranspose_mapMatrix (P.coord r)]
  · change (P.coord r).mapMatrix (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix
        (X * revTranspose (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix X))) =
      (P.coord r).mapMatrix (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix X) *
        revTranspose ((P.coord r).mapMatrix X)
    simp only [map_mul, ← revTranspose_mapMatrix, conj_mapMatrix_conj]

theorem matrixPair_scalar_smul_one (r : Fin (P.k + 1)) (s : D.extension.L) :
    P.matrixPair r (D.upper.scalar s • (1 : Matrix (Fin n) (Fin n) D.upper.M)) =
      (P.coord r (D.upper.scalar s) • 1, P.coord r (D.upper.scalar s) • 1) := by
  refine Prod.ext ?_ ?_
  · change (P.coord r).mapMatrix (D.upper.scalar s • 1) = _
    rw [mapMatrix_smul, map_one]
  · change (P.coord r).mapMatrix (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix
      (D.upper.scalar s • 1)) = _
    simp only [mapMatrix_smul, map_one]
    rw [show D.upper.unitary.coefficientConjugation.toRingHom (D.upper.scalar s) =
      D.upper.scalar s from D.upper_conj_scalar s]

/-- Completed coordinates of extended similitudes: the `r`-th coordinate records the `r`-th
coordinates of the matrix and of the multiplier. -/
def groupMap : D.upper.G →* (Fin (P.k + 1) → CompletedSimilitudeAmbient F n) :=
  MonoidHom.pi fun r =>
    ((Units.map (P.matrixCoord r).toMonoidHom).comp D.upper.matrixUnit).prod
      ((Units.map ((P.coord r).comp D.upper.scalar).toMonoidHom).comp D.upper.multiplier)

theorem groupMap_snd_val (g : D.upper.G) (r : Fin (P.k + 1)) :
    (((P.groupMap g r).2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) =
      P.coord r (D.upper.scalar (D.upper.multiplier g : D.extension.L)) := rfl

/-- The coordinates of the matrix of a similitude and of its conjugate form the similitude pair
of its completed coordinates. -/
theorem matrixPair_matrixUnit (g : D.upper.G) (r : Fin (P.k + 1)) :
    P.matrixPair r
        (D.upper.unitary.matrixCoordinates.symm (D.upper.matrixUnit g : D.upper.unitary.R)) =
      similitudePair F n (P.groupMap g r) := by
  refine Prod.ext rfl ?_
  change (P.coord r).mapMatrix (D.upper.unitary.coefficientConjugation.toRingHom.mapMatrix
    (D.upper.unitary.matrixCoordinates.symm (D.upper.matrixUnit g : D.upper.unitary.R))) = _
  rw [D.upper.coefficientConjugation_matrixUnit g, mapMatrix_smul, ← revTranspose_mapMatrix]
  rfl

/-- The `j`-th power of the action becomes the shifted Frobenius in completed coordinates. -/
theorem groupMap_action_pow [NeZero n] (g : D.upper.G) :
    P.groupMap ((D.action ^ P.j) g) =
      cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k (P.groupMap g) := by
  funext r
  induction r using Fin.lastCases with
  | last =>
    rw [cyclicShiftAut_last]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · change _ = (similitudePair F n (antidiagonalSimilitudeFrobenius F n (P.groupMap g 0))).1
      rw [similitudePair_antidiagonalSimilitudeFrobenius, ← P.matrixPair_matrixUnit]
      ext i l
      change P.coord (Fin.last P.k)
          (fun w => (D.upper.matrixUnit ((D.action ^ P.j) g) : D.upper.unitary.R) w i l) =
        fractionArithmeticFrobenius F (P.coord 0 (D.upper.unitary.coefficientConjugation
          (fun w => (D.upper.matrixUnit g : D.upper.unitary.R) w i l)))
      rw [entry_action_pow, P.coord_wrap]
    · change P.coord (Fin.last P.k) (D.upper.scalar
          (D.upper.multiplier ((D.action ^ P.j) g) : D.extension.L)) =
        fractionArithmeticFrobenius F
          (P.coord 0 (D.upper.scalar (D.upper.multiplier g : D.extension.L)))
      rw [action_pow_multiplier, ← D.coefficientAction_pow_scalar, P.coord_wrap,
        D.upper_conj_scalar]
  | cast r =>
    rw [cyclicShiftAut_castSucc]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · ext i l
      change P.coord r.castSucc
          (fun w => (D.upper.matrixUnit ((D.action ^ P.j) g) : D.upper.unitary.R) w i l) =
        P.coord r.succ (fun w => (D.upper.matrixUnit g : D.upper.unitary.R) w i l)
      rw [entry_action_pow, P.coord_shift]
    · change P.coord r.castSucc (D.upper.scalar
          (D.upper.multiplier ((D.action ^ P.j) g) : D.extension.L)) =
        P.coord r.succ (D.upper.scalar (D.upper.multiplier g : D.extension.L))
      rw [action_pow_multiplier, ← D.coefficientAction_pow_scalar, P.coord_shift]

theorem groupMap_action_pow_mul [NeZero n] (m : ℕ) (g : D.upper.G) :
    P.groupMap ((D.action ^ (P.j * m)) g) =
      (cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k ^ m) (P.groupMap g) := by
  induction m generalizing g with
  | zero =>
    rw [Nat.mul_zero, pow_zero, pow_zero]
    rfl
  | succ m ih =>
    have h1 : D.action ^ (P.j * (m + 1)) = D.action ^ (P.j * m) * D.action ^ P.j := by
      rw [Nat.mul_succ, pow_add]
    have h2 : cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k ^ (m + 1) =
        cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k ^ m *
          cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k :=
      pow_succ _ _
    rw [h1, h2, MulAut.mul_apply, MulAut.mul_apply, ih]
    exact congrArg (cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k ^ m)
      (P.groupMap_action_pow g)

theorem groupMap_fixed [NeZero n] (g : D.upper.G) :
    (cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k ^ D.degree) (P.groupMap g) =
      P.groupMap g := by
  rw [← P.groupMap_action_pow_mul, mul_comm P.j D.degree, pow_mul, D.action_period, one_pow]
  rfl

theorem scalar_eq_of_coord {s t : D.extension.L}
    (h : ∀ r, P.coord r (D.upper.scalar s) = P.coord r (D.upper.scalar t)) : s = t := by
  apply D.upper.scalar_closedEmbedding.injective
  apply P.pairMap_injective
  funext r
  rw [pairMap_apply, pairMap_apply, D.upper_conj_scalar, D.upper_conj_scalar, h r]

theorem groupMap_injective : Function.Injective P.groupMap := by
  intro g g' h
  have hm : D.upper.matrixUnit g = D.upper.matrixUnit g' := by
    apply Units.ext
    apply D.upper.unitary.matrixCoordinates.symm.injective
    apply P.matrixPair_injective
    intro r
    rw [P.matrixPair_matrixUnit, P.matrixPair_matrixUnit, h]
  have hν : D.upper.multiplier g = D.upper.multiplier g' := by
    apply Units.ext
    apply P.scalar_eq_of_coord
    intro r
    rw [← P.groupMap_snd_val g r, ← P.groupMap_snd_val g' r, h]
  exact Subtype.ext (Prod.ext hm hν)

theorem exists_matrix_of_fixed (x : Fin (P.k + 1) → CompletedSimilitudeAmbient F n)
    (hx : ∀ r, (antidiagonalSimilitudeFrobenius F n ^ P.f) (x r) = x r) :
    ∃ X : Matrix (Fin n) (Fin n) D.upper.M, ∀ r, P.matrixPair r X = similitudePair F n (x r) := by
  have h (i l : Fin n) := P.descent (fun r => (similitudePair F n (x r)).1 i l)
    (fun r => (similitudePair F n (x r)).2 i l) fun r =>
      (pairFrobenius_iterate_similitudePair F n P.f (x r) i l).trans (by rw [hx r])
  choose y hy using h
  refine ⟨Matrix.of y, fun r => Prod.ext ?_ ?_⟩
  · ext i l
    exact (hy i l r).1
  · ext i l
    exact (hy i l r).2

theorem exists_scalar_of_fixed (x : Fin (P.k + 1) → CompletedSimilitudeAmbient F n)
    (hx : ∀ r, (antidiagonalSimilitudeFrobenius F n ^ P.f) (x r) = x r) :
    ∃ s : D.extension.L, ∀ r, P.coord r (D.upper.scalar s) =
      (((x r).2 : (FractionRing (Integers F))ˣ) : FractionRing (Integers F)) := by
  obtain ⟨y, hy⟩ := P.descent (fun r => ((x r).2 : FractionRing (Integers F)))
    (fun r => ((x r).2 : FractionRing (Integers F)))
    fun r => pairFrobenius_iterate_units_fixed F n P.f (x r) (hx r)
  have hconj : D.upper.unitary.coefficientConjugation y = y := by
    apply P.pairMap_injective
    funext r
    rw [pairMap_apply, pairMap_apply, (hy r).1, (hy r).2,
      show D.upper.unitary.coefficientConjugation (D.upper.unitary.coefficientConjugation y) = y
        from funext fun w => D.upper.unitary.c_involutive y w, (hy r).1]
  obtain ⟨s, rfl⟩ := (D.upper.fixedCoefficients y).mp hconj
  exact ⟨s, fun r => (hy r).1⟩

/-- A family of completed points fixed by the `f`-th power of Frobenius in every coordinate
comes from an extended similitude. -/
theorem exists_groupMap_eq (x : Fin (P.k + 1) → CompletedSimilitudeAmbient F n)
    (hx : ∀ r, (antidiagonalSimilitudeFrobenius F n ^ P.f) (x r) = x r) :
    ∃ g : D.upper.G, P.groupMap g = x := by
  have hx' : ∀ r, (antidiagonalSimilitudeFrobenius F n ^ P.f) (x⁻¹ r) = x⁻¹ r := fun r => by
    rw [Pi.inv_apply, map_inv, hx r]
  obtain ⟨X, hX⟩ := P.exists_matrix_of_fixed x hx
  obtain ⟨Xi, hXi⟩ := P.exists_matrix_of_fixed x⁻¹ hx'
  obtain ⟨s, hs⟩ := P.exists_scalar_of_fixed x hx
  obtain ⟨t, ht⟩ := P.exists_scalar_of_fixed x⁻¹ hx'
  have hst : s * t = 1 := P.scalar_eq_of_coord fun r => by
    rw [map_mul, map_mul, hs r, ht r, map_one, map_one, Pi.inv_apply, Prod.snd_inv,
      Units.mul_inv]
  have hXXi : X * Xi = 1 := P.matrixPair_injective fun r => by
    rw [map_mul, map_one, hX r, hXi r, Pi.inv_apply, ← similitudePair_mul, mul_inv_cancel,
      similitudePair_one]
  have hXiX : Xi * X = 1 := P.matrixPair_injective fun r => by
    rw [map_mul, map_one, hX r, hXi r, Pi.inv_apply, ← similitudePair_mul, inv_mul_cancel,
      similitudePair_one]
  have hrel : D.upper.unitary.matrixCoordinates X *
      D.upper.adjoint (D.upper.unitary.matrixCoordinates X) =
      algebraMap D.extension.L D.upper.unitary.R s := by
    apply D.upper.unitary.matrixCoordinates.symm.injective
    rw [map_mul, D.upper.matrixCoordinates_symm_adjoint,
      D.upper.matrixCoordinates_symm_algebraMap, RingEquiv.symm_apply_apply]
    apply P.matrixPair_injective
    intro r
    rw [P.matrixPair_mul_revTranspose, P.matrixPair_scalar_smul_one, hX r, hs r]
    exact Prod.ext (similitudePair_relation F n (x r)).1 (similitudePair_relation F n (x r)).2
  refine ⟨⟨(⟨D.upper.unitary.matrixCoordinates X, D.upper.unitary.matrixCoordinates Xi,
      by rw [← map_mul, hXXi, map_one], by rw [← map_mul, hXiX, map_one]⟩,
    ⟨s, t, hst, by rw [mul_comm, hst]⟩), (D.upper.adjoint.mem_similitudes_iff _).mpr hrel⟩, ?_⟩
  funext r
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · change (P.coord r).mapMatrix (D.upper.unitary.matrixCoordinates.symm
      (D.upper.unitary.matrixCoordinates X)) = _
    rw [RingEquiv.symm_apply_apply]
    exact congrArg Prod.fst (hX r)
  · exact hs r

theorem fixed_iff_forall (x : Fin (P.k + 1) → CompletedSimilitudeAmbient F n) :
    (cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k ^ D.degree) x = x ↔
      ∀ r, (antidiagonalSimilitudeFrobenius F n ^ P.f) (x r) = x r := by
  rw [← P.degree_eq, cyclicShiftAut_pow_mul]
  exact ⟨fun h r => congrFun h r, fun h => funext h⟩

/-- The completed coordinates identify extended similitudes with the points of the cyclic
product fixed by the `degree`-th power of the shifted Frobenius. -/
theorem mem_range_groupMap_iff [NeZero n] (x : Fin (P.k + 1) → CompletedSimilitudeAmbient F n) :
    x ∈ Set.range P.groupMap ↔
      (cyclicShiftAut (antidiagonalSimilitudeFrobenius F n) P.k ^ D.degree) x = x := by
  constructor
  · rintro ⟨g, rfl⟩
    exact P.groupMap_fixed g
  · intro hx
    exact P.exists_groupMap_eq x ((P.fixed_iff_forall x).mp hx)

end FieldCompletedCoordinates

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
