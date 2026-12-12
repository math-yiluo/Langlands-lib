import Langlands.BaseChange.Unitary.CompletedSimilitudeTorusHyperspecial
import Langlands.BaseChange.Unitary.CompletedSimilitudeTorusAction
import Langlands.BaseChange.Unitary.SimilitudeFieldLevelTopology
import Langlands.Group.GL.DiagonalLevi

/-! # Fixed-group charts for the completed similitude torus -/

noncomputable section

set_option autoImplicit false

open Topology Langlands.GeneralLinear Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped Classical

namespace Langlands.BaseChange.Unitary.CompletedQuadraticCoefficientChart

variable {F : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
  {n : ℕ} (D : UnramifiedSimilitudeDatum F n) (P : CompletedUnramifiedFieldChart F F)
  (Q : CompletedQuadraticCoefficientChart D.base P)
  (A : CompletedScalarCycle D.extension D.generator D.degree)

local notation "Kc" => FractionRing (Integers F)
local notation "ι" => Fin (A.cycle.lengthPred + 1)
local notation "T" => (Fin n → Kcˣ) × Kcˣ
local notation "V" => Q.completedLevel D P A
local notation "E" => Q.upperEvaluations D P A

local instance : TopologicalSpace Kc := frobeniusCompletionTopology F
local instance : ValuativeRel Kc := frobeniusCompletionValuativeRel F
local instance : IsValuativeTopology Kc := frobeniusCompletion_isValuativeTopology F

/-- The Kottwitz twisting exponent is the coprime power of arithmetic Frobenius
that induces the prescribed cyclic generator. -/
def completedTwist : KottwitzTwist (V).l where
  j := A.power
  a := -Nat.gcdB D.degree A.power
  b := Nat.gcdA D.degree A.power
  bezout := by
    change Nat.gcdA D.degree A.power * (D.degree : ℤ) -
      -Nat.gcdB D.degree A.power * (A.power : ℤ) = 1
    have h := Nat.gcd_eq_gcd_ab D.degree A.power
    rw [A.coprime.symm.gcd_eq_one, Nat.cast_one] at h
    simpa only [neg_mul, sub_neg_eq_add, mul_comm (Nat.gcdA _ _), mul_comm (Nat.gcdB _ _)] using h.symm

/-- The multiplier chart collects the second coordinates into a unit of the scalar product. -/
def completedMultiplierChart : (ι → T) →* (ι → Kc)ˣ :=
  MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun i => (MonoidHom.snd _ _).comp (Pi.evalMonoidHom _ i))

omit [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)] in
theorem completedMultiplierChart_evalTorus (x : D.upper.T) :
    completedMultiplierChart D A ((E).evalTorus x) =
      Units.map (RingHom.pi A.coordinate).toMonoidHom (D.upper.multiplier x.val) := by
  apply Units.ext
  rfl

private def pairProjection (b : Bool) : Kc × Kc →+* Kc :=
  if b then RingHom.snd Kc Kc else RingHom.fst Kc Kc

private def coefficientEvaluation (j : ι × Bool) : D.upper.M →+* Kc :=
  (pairProjection (F := F) j.2).comp ((E).pair j.1)

private theorem exists_coefficientEvaluation_one (w : D.upper.unitary.W) :
    ∃ j : ι × Bool, Q.coefficientEvaluation D P A j (Pi.single w 1) = 1 := by
  let e : D.upper.M := Pi.single w 1
  have hid : IsIdempotentElem e := by
    change Pi.single w 1 * Pi.single w 1 = (Pi.single w 1 : D.upper.M)
    rw [← Pi.single_mul, mul_one]
  by_contra h
  push Not at h
  have hz (j : ι × Bool) : Q.coefficientEvaluation D P A j e = 0 :=
    (IsIdempotentElem.iff_eq_zero_or_one.mp (hid.map (Q.coefficientEvaluation D P A j))).resolve_right
      (h j)
  have he : e = 0 := (Q.isEmbedding_upperEvaluations D P A).injective (funext fun i =>
    Prod.ext ((hz (i, false)).trans (congrArg Prod.fst (map_zero ((E).pair i))).symm)
      ((hz (i, true)).trans (congrArg Prod.snd (map_zero ((E).pair i))).symm))
  have hw := congrFun he w
  simp [e] at hw

private def coefficientIndex (w : D.upper.unitary.W) : ι × Bool :=
  Classical.choose (Q.exists_coefficientEvaluation_one D P A w)

/-- Realize an upper coefficient factor in the completed unramified field.
One of the paired evaluations sends its supporting idempotent to one. -/
def completedCoefficientMap (w : D.upper.unitary.W) : D.upper.unitary.B w →+* Kc where
  toFun s := Q.coefficientEvaluation D P A (Q.coefficientIndex D P A w) (Pi.single w s)
  map_one' := Classical.choose_spec (Q.exists_coefficientEvaluation_one D P A w)
  map_mul' s t := by rw [← map_mul, ← Pi.single_mul]
  map_zero' := by rw [Pi.single_zero, map_zero]
  map_add' s t := by rw [← map_add, ← Pi.single_add]

private theorem coefficientEvaluation_eq (w : D.upper.unitary.W) (y : D.upper.M) :
    Q.coefficientEvaluation D P A (Q.coefficientIndex D P A w) y =
      Q.completedCoefficientMap D P A w (y w) := by
  have hy : y * Pi.single w 1 = Pi.single w (y w) := by
    funext w'
    by_cases hw' : w' = w
    · subst w'
      simp
    · simp [Pi.single_eq_of_ne hw']
  change Q.coefficientEvaluation D P A (Q.coefficientIndex D P A w) y =
    Q.coefficientEvaluation D P A (Q.coefficientIndex D P A w) (Pi.single w (y w))
  have h1 : Q.coefficientEvaluation D P A (Q.coefficientIndex D P A w) (Pi.single w 1) = 1 :=
    Classical.choose_spec (Q.exists_coefficientEvaluation_one D P A w)
  rw [← hy, map_mul, h1, mul_one]

/-- The two evaluations of a diagonal entry give diagonal matrices in every block Levi. -/
def completedMatrixChart (w : D.upper.unitary.W) (B : BlockShape n) :
    (ι → T) →* B.leviSubgroup Kc :=
  (B.leviEquiv Kc).toMonoidHom.comp ((B.diagonalLevi Kc).comp (MonoidHom.pi fun k =>
    (Units.map (pairProjection (F := F) (Q.coefficientIndex D P A w).2).toMonoidHom).comp
      ((Units.map (Pi.evalRingHom _ (Q.coefficientIndex D P A w).1).toMonoidHom).comp
        (QuadraticEvaluationFamily.torusPairs k))))

theorem completedMatrixChart_evalTorus (x : D.upper.T) (w : D.upper.unitary.W) (B : BlockShape n) :
    (Q.completedMatrixChart D P A w B ((E).evalTorus x)).val =
      Units.map (RingHom.mapMatrix (Q.completedCoefficientMap D P A w)).toMonoidHom
        (MulEquiv.piUnits (D.upper.matrixUnit x.val) w) := by
  let j := Q.coefficientIndex D P A w
  let a (k : Fin n) :=
    Units.map (pairProjection (F := F) j.2).toMonoidHom
      (Units.map (Pi.evalRingHom _ j.1).toMonoidHom
        (QuadraticEvaluationFamily.torusPairs k ((E).evalTorus x)))
  change B.leviEmbedding Kc (B.diagonalLevi Kc a) = _
  rw [B.leviEmbedding_diagonalLevi Kc a, ← D.upper.diagonalUnits_torusDiagonal x]
  apply Units.ext
  ext i k
  change (BlockShape.singletons n).blockScalar Kc a i k =
    Q.completedCoefficientMap D P A w ((D.upper.diagonalUnits (D.upper.torusDiagonal x) :
      D.upper.unitary.R) w i k)
  rw [BlockShape.singletons_blockScalar_apply, D.upper.diagonalUnits_apply, Matrix.diagonal_apply]
  split_ifs with h
  · change (a i : Kc) = Q.completedCoefficientMap D P A w ((D.upper.torusDiagonal x i : D.upper.M) w)
    dsimp only [a]
    rw [(E).torusPairs_evalTorus]
    exact Q.coefficientEvaluation_eq D P A w (D.upper.torusDiagonal x i)
  · exact (map_zero _).symm

variable [NeZero n]

private theorem isEmbedding_evalBaseTorus : IsEmbedding (Q.evalBaseTorus D P A) := by
  have h : IsEmbedding (Q.baseEvaluations D P).evalTorus :=
    (Q.baseEvaluations D P).isEmbedding_evalTorus
      (continuous_pi fun _ => P.embedding.isEmbedding.continuous)
      (Q.isEmbedding_baseEvaluations D P)
  have hUnit : IsEmbedding (fun x : D.base.T => (Q.baseEvaluations D P).evalTorus x ()) := by
    apply IsEmbedding.of_comp ((continuous_apply ()).comp h.continuous)
      (continuous_pi fun _ : Unit => continuous_id)
    have he : (fun x : D.base.T => fun _ : Unit => (Q.baseEvaluations D P).evalTorus x ()) =
        (Q.baseEvaluations D P).evalTorus := by
      funext x i
      cases i
      rfl
    simpa only [Function.comp_def, id_eq, he] using h
  exact IsEmbedding.of_comp (continuous_pi fun _ => hUnit.continuous)
    (continuous_apply (0 : ι)) hUnit

/-- The base torus is topologically isomorphic to the arithmetic fixed group. -/
def baseTorusEquiv : D.base.T ≃ₜ* (V).G :=
  subgroupEquivOfIsEmbedding (Q.evalBaseTorus D P A) (Q.isEmbedding_evalBaseTorus D P A) (V).G
    (Q.fixed_cyclicBaseTorus D P A)

@[simp] theorem baseTorusEquiv_val (x : D.base.T) :
    (Q.baseTorusEquiv D P A x : ι → T) = Q.evalBaseTorus D P A x := rfl

/-- The upper torus is topologically isomorphic to the degree-Frobenius fixed group. -/
def upperTorusEquiv : D.upper.T ≃ₜ* (V).GE :=
  subgroupEquivOfIsEmbedding (Q.upperEvaluations D P A).evalTorus
    ((Q.upperEvaluations D P A).isEmbedding_evalTorus A.isEmbedding_coordinates.continuous
      (Q.isEmbedding_upperEvaluations D P A)) (V).GE (Q.fixed_cyclicUpperTorus D P A)

@[simp] theorem upperTorusEquiv_val (x : D.upper.T) :
    (Q.upperTorusEquiv D P A x : ι → T) = (Q.upperEvaluations D P A).evalTorus x := rfl

end Langlands.BaseChange.Unitary.CompletedQuadraticCoefficientChart
