import Langlands.BaseChange.Unitary.CompletedSimilitudeTorusFixed

/-!
# Base change and cyclic action of the completed torus

The arithmetic shift obeys the scalar cycle on the multiplier and on both
scalar coordinates of each quadratic diagonal entry. Its prescribed power
therefore realizes the cyclic generator on the upper torus.
-/

open Langlands.LocalGalois.Separable.UnramifiedCompletion

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.CompletedQuadraticCoefficientChart

variable {F : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {n : ℕ} (D : UnramifiedSimilitudeDatum F n) (P : CompletedUnramifiedFieldChart F F)
  (Q : CompletedQuadraticCoefficientChart D.base P)
  (A : CompletedScalarCycle D.extension D.generator D.degree)

local notation "Kc" => FractionRing (Integers F)
local notation "ι" => Fin (A.cycle.lengthPred + 1)
local notation "T" => (Fin n → Kcˣ) × Kcˣ
local notation "σ" => fractionArithmeticFrobenius F
local notation "Φ" =>
  similitudeTorusFrobenius (n := n) (Units.mapEquiv (RingEquiv.toMulEquiv σ)) Q.exchanges
local notation "S" => cyclicLangShift (m := A.cycle.lengthPred) Φ
local notation "U" => Q.upperEvaluations D P A
local notation "v" => Q.coordinate (Q.traceZero : D.base.M)

/-- Scalar extension in the completed coordinates repeats the base tuple. -/
theorem evalTorus_baseChange (x : D.base.T) :
    letI := P.embedding.isDomain
    ∃ y : D.upper.T, y.val = D.baseChange x.val ∧ (U).evalTorus y = Q.evalBaseTorus D P A x := by
  let := P.embedding.isDomain
  have h : D.baseChange x.val ∈ D.upper.T := by
    apply (D.upper.mem_T_iff _).mpr
    intro i j hij
    change D.coefficientExtend (D.base.linearMatrix x.val i j) = 0
    rw [(D.base.mem_T_iff _).mp x.property hij, map_zero]
  let y : D.upper.T := ⟨D.baseChange x.val, h⟩
  refine ⟨y, rfl, funext fun i => Prod.ext ?_ ?_⟩
  · funext k
    apply Units.ext
    change Q.extend D P (A.coordinate i) (A.coordinate_algebraMap P i)
      (D.coefficientExtend (D.base.torusDiagonal x k : D.base.M)) = _
    exact Q.extend_coefficientExtend D P (A.coordinate i) (A.coordinate_algebraMap P i) _
  · apply Units.ext
    change A.coordinate i (algebraMap F D.extension.L (D.base.multiplier x.val : F)) =
      P.embedding.fieldMap (D.base.multiplier x.val : F)
    exact DFunLike.congr_fun (A.coordinate_algebraMap P i) _

variable [IsDomain (Integers F)]

/-- The arithmetic shift on the completed split diagonal torus. -/
def torusShift : MulAut (ι → T) := S

set_option maxHeartbeats 800000 in
private theorem multiplier_shift_pow (x : ι → T) (s : D.extension.L)
    (h : ∀ i, ((x i).2 : Kc) = A.coordinate i s) (d : ℕ) (i : ι) :
    ((((S ^ d) x i).2 : Kcˣ) : Kc) = A.coordinate i ((A.generator ^ d) s) := by
  induction d generalizing i with
  | zero => exact h i
  | succ d ih =>
    have hg : (A.generator ^ (d + 1)) s = A.generator ((A.generator ^ d) s) := by
      rw [pow_succ' A.generator]
      rfl
    rw [pow_succ' S, MulAut.mul_apply, hg]
    induction i using Fin.lastCases with
    | cast j =>
      rw [cyclicLangShift_castSucc]
      exact (ih j.succ).trans (A.coordinate_shift ((A.generator ^ d) s) j).symm
    | last =>
      rw [cyclicLangShift_last, A.coordinate_wrap ((A.generator ^ d) s)]
      simpa only [pow_one, ih 0] using
        QuadraticEvaluationFamily.multiplier_frobenius_pow σ Q.exchanges 1 ((S ^ d) x 0)

private theorem evalTorus_pair_formula (x : D.upper.T) (k : Fin n)
    (a b : D.extension.L)
    (h : (D.upper.torusDiagonal x k : D.upper.M) =
      D.upper.scalar a + D.upper.scalar b * ((U).traceZero : D.upper.M)) (i : ι) :
    (QuadraticEvaluationFamily.torusPairs k ((U).evalTorus x) : ι → Kc × Kc) i =
      (A.coordinate i a + A.coordinate i b * v, A.coordinate i a - A.coordinate i b * v) := by
  rw [(U).torusPairs_evalTorus]
  change (U).pair i (D.upper.torusDiagonal x k : D.upper.M) = _
  rw [h, (U).pair_formula]
  have hv : (U).value i = v :=
    Q.extend_coefficientExtend D P (A.coordinate i) (A.coordinate_algebraMap P i) _
  rw [hv]
  rfl

set_option maxHeartbeats 800000 in
private theorem pair_shift_pow (x : ι → T) (k : Fin n) (a b : D.extension.L)
    (h : ∀ i, (QuadraticEvaluationFamily.torusPairs k x : ι → Kc × Kc) i =
      (A.coordinate i a + A.coordinate i b * v, A.coordinate i a - A.coordinate i b * v))
    (d : ℕ) (i : ι) :
    (QuadraticEvaluationFamily.torusPairs k ((S ^ d) x) : ι → Kc × Kc) i =
      (A.coordinate i ((A.generator ^ d) a) + A.coordinate i ((A.generator ^ d) b) * v,
        A.coordinate i ((A.generator ^ d) a) - A.coordinate i ((A.generator ^ d) b) * v) := by
  let pair (z : T) : Kc × Kc := ((z.1 k : Kc), ((z.2 * (z.1 k.rev)⁻¹ : Kcˣ) : Kc))
  change ∀ i, pair (x i) = _ at h
  change pair ((S ^ d) x i) = _
  have hv : σ v = if Q.exchanges then -v else v := by
    rw [Q.map_frobenius]
    split <;> simp only [Q.conjugate_traceZero, map_neg]
  induction d generalizing i with
  | zero => exact h i
  | succ d ih =>
    have hg (z : D.extension.L) : (A.generator ^ (d + 1)) z = A.generator ((A.generator ^ d) z) := by
      rw [pow_succ' A.generator]
      rfl
    rw [pow_succ' S, MulAut.mul_apply, hg a, hg b]
    induction i using Fin.lastCases with
    | cast j =>
      rw [cyclicLangShift_castSucc, A.coordinate_shift ((A.generator ^ d) a) j,
        A.coordinate_shift ((A.generator ^ d) b) j, ih j.succ]
    | last =>
      let y := (S ^ d) x
      have hw : pair (Φ (y 0)) = quadraticFrobenius σ Q.exchanges (pair (y 0)) := by
        simpa only [pow_one, QuadraticEvaluationFamily.torusPairs_val, pair] using
          QuadraticEvaluationFamily.torusPairs_frobenius_pow σ Q.exchanges 1 y 0 k
      rw [cyclicLangShift_last, hw, ih 0, A.coordinate_wrap ((A.generator ^ d) a),
        A.coordinate_wrap ((A.generator ^ d) b)]
      cases he : Q.exchanges <;>
        simp [quadraticFrobenius, he, hv, sub_eq_add_neg]

variable [NeZero n]

set_option maxHeartbeats 800000 in
/-- The given cyclic generator acts by its power of the completed arithmetic shift. -/
theorem evalTorus_action (x : D.upper.T) :
    ∃ y : D.upper.T, y.val = D.action x.val ∧
      (U).evalTorus y = (Q.torusShift D P A ^ A.power) ((U).evalTorus x) := by
  have h : D.action x.val ∈ D.upper.T := by
    apply (D.upper.mem_T_iff _).mpr
    intro i j hij
    change D.coefficientAction (D.upper.linearMatrix x.val i j) = 0
    rw [(D.upper.mem_T_iff _).mp x.property hij, map_zero]
  let y : D.upper.T := ⟨D.action x.val, h⟩
  have hg (s : D.extension.L) : (A.generator ^ A.power) s = D.generator s :=
    DFunLike.congr_fun A.generator_pow s
  refine ⟨y, rfl, funext fun i => Prod.ext ?_ ?_⟩
  · funext k
    apply Units.ext
    obtain ⟨a, b, hab⟩ := D.upper.exists_scalar_add_traceZero (U).two_isUnit (U).traceZero
      (U).conjugate_traceZero (D.upper.torusDiagonal x k)
    have hy : (D.upper.torusDiagonal y k : D.upper.M) = D.upper.scalar (D.generator a) +
        D.upper.scalar (D.generator b) * ((U).traceZero : D.upper.M) := by
      change D.coefficientAction (D.upper.torusDiagonal x k : D.upper.M) = _
      rw [hab]
      simp only [map_add, map_mul, D.coefficientAction_scalar, upperEvaluations, Units.coe_map,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, D.coefficientAction_extend]
    have hp := Q.pair_shift_pow D P A ((U).evalTorus x) k a b
      (Q.evalTorus_pair_formula D P A x k a b hab) A.power i
    rw [hg a, hg b] at hp
    exact congrArg Prod.fst ((Q.evalTorus_pair_formula D P A y k
      (D.generator a) (D.generator b) hy i).trans hp.symm)
  · apply Units.ext
    change A.coordinate i (D.generator (D.upper.multiplier x.val : D.extension.L)) = _
    have hm := Q.multiplier_shift_pow D P A ((U).evalTorus x) (D.upper.multiplier x.val)
      (fun _ => rfl) A.power i
    rw [hg (D.upper.multiplier x.val)] at hm
    exact hm.symm

end Langlands.BaseChange.Unitary.CompletedQuadraticCoefficientChart
