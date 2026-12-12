import Langlands.BaseChange.Unitary.CompletedScalarCycle
import Langlands.BaseChange.Unitary.QuadraticEvaluationFamily

/-!
# Fixed images of the completed quadratic evaluations

Arithmetic Frobenius acts on the two evaluations of the quadratic algebra, with
an exchange in the field case. The recovered scalar coordinates give the fixed
image of this action at the base and upper residue degrees.
-/

noncomputable section

set_option autoImplicit false

open Topology ValuativeRel Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

/-- Apply the field automorphism in both coordinates, exchanging them when indicated. -/
def quadraticFrobenius {K : Type*} [Field K] (σ : K ≃+* K) (exchanges : Bool) :
    (K × K) ≃+* (K × K) :=
  if exchanges then (RingEquiv.prodCongr σ σ).trans RingEquiv.prodComm
  else RingEquiv.prodCongr σ σ

namespace QuadraticEvaluationFamily

variable {S K : Type*} [CommRing S] [TopologicalSpace S] [Field K] [CharZero K]
  {I : Type*} {n : ℕ} {C : SimilitudeModel S n}
  (E : QuadraticEvaluationFamily (K := K) (I := I) C)

/-- A common power of paired Frobenius fixes an evaluation family precisely when
it fixes both recovered scalar families. -/
theorem pow_quadraticFrobenius_fixed_iff (σ : K ≃+* K) (exchanges : Bool)
    (ht : ∀ i, σ (E.value i) = if exchanges then -E.value i else E.value i)
    (d : ℕ) (x : I → K × K) :
    (∀ i, (quadraticFrobenius σ exchanges ^ d) (x i) = x i) ↔
      (∀ i, (σ ^ d) (firstScalar x i) = firstScalar x i) ∧
      (∀ i, (σ ^ d) (E.secondScalar x i) = E.secondScalar x i) := by
  let shift (k : ℕ) (i : I) := (quadraticFrobenius σ exchanges ^ k) (x i)
  have step (y : I → K × K) (i : I) :
      let z := fun j => quadraticFrobenius σ exchanges (y j)
      firstScalar z i = σ (firstScalar y i) ∧ E.secondScalar z i = σ (E.secondScalar y i) := by
    specialize ht i
    cases exchanges <;>
      simp only [quadraticFrobenius, Bool.false_eq_true, ↓reduceIte, RingEquiv.trans_apply,
        RingEquiv.coe_prodCongr, RingEquiv.coe_prodComm, Prod.map, Prod.swap,
        firstScalar, secondScalar, map_div₀,
        map_add, map_sub, map_mul, map_ofNat] at ht ⊢
    · exact ⟨True.intro, by rw [ht]⟩
    · change _ = _ ∧ (σ (y i).2 - σ (y i).1) / (2 * E.value i) =
        (σ (y i).1 - σ (y i).2) / (2 * σ (E.value i))
      refine ⟨by rw [add_comm], ?_⟩
      rw [ht, mul_neg, div_neg, ← neg_div, neg_sub]
  have recover (k : ℕ) (i : I) :
      firstScalar (shift k) i = (σ ^ k) (firstScalar x i) ∧
        E.secondScalar (shift k) i = (σ ^ k) (E.secondScalar x i) := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hz : shift (k + 1) = fun j => quadraticFrobenius σ exchanges (shift k j) := by
        funext j
        simp only [shift, pow_succ', RingAut.mul_apply]
      rw [hz, pow_succ', RingAut.mul_apply, RingAut.mul_apply, ← ih.1, ← ih.2]
      exact step (shift k) i
  constructor
  · intro h
    have he : shift d = x := funext h
    exact ⟨fun i => (he ▸ recover d i).1.symm, fun i => (he ▸ recover d i).2.symm⟩
  · rintro ⟨ha, hb⟩ i
    change shift d i = x i
    rw [← E.scalar_of_pair (shift d) i, ← E.scalar_of_pair x i,
      (recover d i).1, (recover d i).2, ha i, hb i]

end QuadraticEvaluationFamily

section Completed

variable {F : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)
  (P : CompletedUnramifiedFieldChart F F)

local notation "Kc" => FractionRing (Integers F)

namespace CompletedQuadraticCoefficientChart

variable (Q : CompletedQuadraticCoefficientChart D.base P)

/-- The base coefficient evaluations use a single scalar coordinate. -/
def baseEvaluations :
    letI := P.embedding.isDomain
    QuadraticEvaluationFamily (K := Kc) (I := Unit) D.base := by
  let := P.embedding.isDomain
  exact {
    scalar := (Pi.constRingHom Unit Kc).comp P.embedding.fieldMap
    coordinate := fun _ => Q.coordinate
    map_scalar := fun _ => Q.map_scalar
    two_isUnit := isUnit_iff_ne_zero.mpr two_ne_zero
    traceZero := Q.traceZero
    conjugate_traceZero := Q.conjugate_traceZero }

variable (A : CompletedScalarCycle D.extension D.generator D.degree)

/-- The upper coefficient evaluations use the coordinates of the arithmetic scalar cycle. -/
def upperEvaluations :
    letI := P.embedding.isDomain
    QuadraticEvaluationFamily (K := Kc) (I := Fin (A.cycle.lengthPred + 1)) D.upper := by
  let := P.embedding.isDomain
  exact {
    scalar := RingHom.pi A.coordinate
    coordinate := fun i => Q.extend D P (A.coordinate i) (A.coordinate_algebraMap P i)
    map_scalar := fun i => Q.extend_scalar D P (A.coordinate i) (A.coordinate_algebraMap P i)
    two_isUnit :=
      (map_ofNat (algebraMap F D.extension.L) 2) ▸
        (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map (algebraMap F D.extension.L)
    traceZero := Units.map D.coefficientExtend.toMonoidHom Q.traceZero
    conjugate_traceZero := Q.conjugate_extendedTraceZero D P }

private theorem completionCharZero (P : CompletedUnramifiedFieldChart F F) : CharZero Kc := by
  constructor
  intro a b h
  exact CharZero.cast_injective (R := F) (P.embedding.fieldMap.injective
    (by simpa only [map_natCast] using h))

private theorem frobenius_traceZero :
    fractionArithmeticFrobenius F (Q.coordinate (Q.traceZero : D.base.M)) =
      if Q.exchanges then -Q.coordinate (Q.traceZero : D.base.M)
      else Q.coordinate (Q.traceZero : D.base.M) := by
  rw [Q.map_frobenius]
  split <;> simp only [Q.conjugate_traceZero, map_neg]

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

local instance completionRel : ValuativeRel Kc := frobeniusCompletionValuativeRel F
local instance completionTopology : TopologicalSpace Kc := frobeniusCompletionTopology F
local instance completionValuativeTopology : IsValuativeTopology Kc :=
  frobeniusCompletion_isValuativeTopology F

theorem isEmbedding_baseEvaluations :
    IsEmbedding (fun x : D.base.M => fun i => (Q.baseEvaluations D P).pair i x) := by
  let := completionCharZero P
  apply (Q.baseEvaluations D P).isEmbedding_pair
  apply IsEmbedding.of_comp (continuous_pi fun _ => P.embedding.isEmbedding.continuous)
    (continuous_apply ())
  exact P.embedding.isEmbedding

theorem isEmbedding_upperEvaluations :
    IsEmbedding (fun x : D.upper.M => fun i => (Q.upperEvaluations D P A).pair i x) := by
  let := completionCharZero P
  exact (Q.upperEvaluations D P A).isEmbedding_pair A.isEmbedding_coordinates

omit [IsDiscreteValuationRing (Integers F)] in
theorem fixed_baseEvaluations (x : Unit → Kc × Kc) :
    (∀ i, quadraticFrobenius (fractionArithmeticFrobenius F) Q.exchanges (x i) = x i) ↔
      x ∈ Set.range (fun b : D.base.M => fun i => (Q.baseEvaluations D P).pair i b) := by
  let := completionCharZero P
  rw [(Q.baseEvaluations D P).mem_range_pair]
  have h (y : Unit → Kc) :
      (∀ i, (fractionArithmeticFrobenius F ^ 1) (y i) = y i) ↔
        y ∈ Set.range (Q.baseEvaluations D P).scalar := by
    have he : y () ∈ Set.range P.embedding.fieldMap ↔
        y ∈ Set.range (Q.baseEvaluations D P).scalar := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, funext fun i => by cases i; exact ha⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
    rw [← he, ← P.embedding.fixedField]
    rw [show Module.finrank F F = 1 from Module.finrank_self F]
    exact ⟨fun h => h (), fun h i => by cases i; exact h⟩
  rw [← h, ← h]
  simpa only [pow_one] using (Q.baseEvaluations D P).pow_quadraticFrobenius_fixed_iff
    (fractionArithmeticFrobenius F) Q.exchanges (fun _ => Q.frobenius_traceZero D P) 1 x

omit [IsDiscreteValuationRing (Integers F)] in
theorem fixed_upperEvaluations (x : Fin (A.cycle.lengthPred + 1) → Kc × Kc) :
    (∀ i, (quadraticFrobenius (fractionArithmeticFrobenius F) Q.exchanges ^
      A.cycle.fieldDegree) (x i) = x i) ↔
      x ∈ Set.range (fun b : D.upper.M => fun i => (Q.upperEvaluations D P A).pair i b) := by
  let := completionCharZero P
  rw [(Q.upperEvaluations D P A).mem_range_pair]
  have h (y : Fin (A.cycle.lengthPred + 1) → Kc) :
      (∀ i, (fractionArithmeticFrobenius F ^ A.cycle.fieldDegree) (y i) = y i) ↔
        y ∈ Set.range (Q.upperEvaluations D P A).scalar :=
    (A.fixed_coordinates y).trans
      ⟨fun ⟨a, ha⟩ => ⟨a, funext ha⟩, fun ⟨a, ha⟩ => ⟨a, congrFun ha⟩⟩
  rw [← h, ← h]
  apply (Q.upperEvaluations D P A).pow_quadraticFrobenius_fixed_iff
  intro i
  change fractionArithmeticFrobenius F
    (Q.extend D P (A.coordinate i) (A.coordinate_algebraMap P i)
      (D.coefficientExtend (Q.traceZero : D.base.M))) = _
  simp only [QuadraticEvaluationFamily.value, upperEvaluations, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, extend_coefficientExtend]
  exact Q.frobenius_traceZero D P

end CompletedQuadraticCoefficientChart

end Completed

end Langlands.BaseChange.Unitary
