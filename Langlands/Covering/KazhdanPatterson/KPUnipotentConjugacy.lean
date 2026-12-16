import Langlands.Covering.KazhdanPatterson.KPLeviJordan
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitFiniteness
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleElementCentralizer
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Conjugacy of unipotent powers in semisimple algebras -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Algebra _root_.Polynomial Module LinearMap MulOpposite
open HarmonicAnalysis.UnitConjugation

/-- Multiplication by a commuting unit preserves the conjugacy class of
any nilpotent element. -/
def NilpotentUnitConjugacy (A : Type*) [Ring A] : Prop :=
  ∀ x b : A, IsNilpotent x → IsUnit b → Commute x b →
    ∃ a : Aˣ, a.val * x = x * b * a.val

namespace NilpotentUnitConjugacy

theorem endomorphisms (D : Type*) [DivisionRing D] (V : Type*) [AddCommGroup V] [Module D V]
    [FiniteDimensional D V] : NilpotentUnitConjugacy (End D V) := by
  intro x b hx hb hc
  have he (m : ℕ) : range (x ^ m) = range ((x * b) ^ m) := by
    rw [hc.mul_pow]
    symm
    apply range_comp_of_range_eq_top
    rw [range_eq_top]
    obtain ⟨u, hu⟩ := hb.pow m
    rw [← hu]
    exact (GeneralLinearGroup.toLinearEquiv u).surjective
  obtain ⟨e, h⟩ := exists_intertwiningEquiv_of_nilpotent_rank_powers x (x * b) hx
    (hc.isNilpotent_mul_right hx) (fun m => by rw [he m])
  exact ⟨GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext h⟩

theorem of_equiv {A R : Type*} [Ring A] [Ring R] (e : A ≃+* R) (h : NilpotentUnitConjugacy R) :
    NilpotentUnitConjugacy A := by
  intro x b hx hb hc
  obtain ⟨a, ha⟩ := h (e x) (e b) (hx.map e) (hb.map e) (hc.map e)
  refine ⟨Units.map e.symm.toMonoidHom a, ?_⟩
  change e.symm a.val * x = x * b * e.symm a.val
  simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm ha

theorem opposite {A : Type*} [Ring A] (h : NilpotentUnitConjugacy A) :
    NilpotentUnitConjugacy Aᵐᵒᵖ := by
  intro x b hx hb hc
  have he : Commute x.unop b.unop := congrArg unop hc.eq.symm
  obtain ⟨a, ha⟩ := h x.unop b.unop hx.unop hb.unop he
  refine ⟨Units.opEquiv.symm (op a⁻¹), unop_injective ?_⟩
  change x.unop * (a⁻¹).val = (a⁻¹).val * (b.unop * x.unop)
  rw [← he.eq, ← Units.mul_right_inj a, ← mul_assoc, ha, mul_assoc, Units.mul_inv, mul_one,
    ← mul_assoc, Units.mul_inv, one_mul]

theorem pi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] (h : ∀ i, NilpotentUnitConjugacy (A i)) :
    NilpotentUnitConjugacy (∀ i, A i) := by
  intro x b hx hb hc
  choose a ha using fun i => h i _ _ (hx.map (Pi.evalRingHom A i))
    (hb.map (Pi.evalRingHom A i)) (hc.map (Pi.evalRingHom A i))
  exact ⟨MulEquiv.piUnits.symm a, funext ha⟩

/-- Reduce to the ranks of the powers in each Wedderburn factor. -/
theorem semisimple (A : Type*) [Ring A] [IsSemisimpleRing A] : NilpotentUnitConjugacy A := by
  obtain ⟨n, D, d, hD, _, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing A
  let (i : Fin n) : DivisionRing (D i) := hD i
  exact of_equiv e (pi fun i => of_equiv
    (matrixRingEquivEndVecMulOpposite (ι := Fin (d i)) (A := D i))
    (opposite (endomorphisms (D i) (Fin (d i) → D i))))

end NilpotentUnitConjugacy

section Algebra
variable (F : Type*) [Field F] [CharZero F] {A : Type*} [Ring A] [Algebra F A]

include F in
/-- On a unipotent element the geometric sum is a unit, since its reduction
modulo the nilpotent difference from one is the scalar `n`. -/
theorem isUnit_geom_sum_unipotent {x : A} (hx : IsNilpotent (x - 1)) (n : ℕ) [NeZero n] :
    IsUnit (∑ i ∈ Finset.range n, x ^ i) := by
  let T := F[x]
  let u : T := ⟨x, self_mem_adjoin_singleton F x⟩
  have hn : IsNilpotent (u - 1) := by
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, Subtype.ext (by rw [Subalgebra.coe_pow]; exact hm)⟩
  let p : F[X] := ∑ i ∈ Finset.range n, X ^ i
  have h1 : IsUnit (aeval (1 : T) p) := by
    have h : IsUnit (n : F) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
    simpa [p] using h.map (algebraMap F T)
  have h := (isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub h1 hn).map T.val
  simpa [p, u] using h

include F in
/-- Every positive power of a unipotent element in a semisimple algebra of
characteristic zero lies in its orbit under the unit group. -/
theorem unipotent_pow_conjugate [IsSemisimpleRing A] {x : A} (hx : IsNilpotent (x - 1))
    (n : ℕ) [NeZero n] : ∃ a : Aˣ, a.val * x = x ^ n * a.val := by
  have hc : Commute (x - 1) (∑ i ∈ Finset.range n, x ^ i) :=
    (mul_geom_sum x n).trans (geom_sum_mul x n).symm
  obtain ⟨a, ha⟩ := NilpotentUnitConjugacy.semisimple A _ _ hx (isUnit_geom_sum_unipotent F hx n) hc
  rw [mul_geom_sum, mul_sub, mul_one, sub_mul, one_mul] at ha
  exact ⟨a, sub_left_inj.mp ha⟩

end Algebra

variable {F : Type} [Field F] [CharZero F] {r : ℕ}

/-- The unipotent factor of an invertible matrix. -/
def kpUnipotentPart (x : GeneralLinear r F) : GeneralLinear r F := (kpSemisimplePart x)⁻¹ * x

theorem kpJordan_factors (x : GeneralLinear r F) :
    kpSemisimplePart x * kpUnipotentPart x = x ∧
      Commute (kpSemisimplePart x) (kpUnipotentPart x) ∧ IsNilpotent ((kpUnipotentPart x).val - 1) := by
  let s := kpSemisimplePart x
  have hc : Commute x s := Units.ext (commute_of_mem_adjoin_self
    (matrixSemisimplePart_mem_adjoin x.val)).eq
  refine ⟨mul_inv_cancel_left _ _, ((Commute.refl s).inv_right.mul_right hc.symm), ?_⟩
  have h : Commute (s⁻¹).val (x.val - s.val) :=
    (show Commute (s⁻¹).val x.val from congrArg Units.val hc.symm.inv_left.eq).sub_right
      (show Commute (s⁻¹).val s.val from congrArg Units.val (Commute.refl s).inv_left.eq)
  have hn := h.isNilpotent_mul_left (isNilpotent_sub_matrixSemisimplePart x.val)
  rw [mul_sub, Units.inv_mul] at hn
  exact hn

theorem kpUnipotentPart_pow_conjugate (x : GeneralLinear r F) (n : ℕ) [NeZero n] :
    ∃ a : GeneralLinear r F, Commute (kpSemisimplePart x) a ∧
      a * kpUnipotentPart x = kpUnipotentPart x ^ n * a := by
  let s := (kpSemisimplePart x).val
  let T := Subalgebra.centralizer F ({s} : Set (Matrix (Fin r) (Fin r) F))
  let L : Matrix (Fin r) (Fin r) F ≃ₐ[F] End F (Fin r → F) := Matrix.toLinAlgEquiv'
  have hs : (L s).IsSemisimple := matrixSemisimplePart_isSemisimple x.val
  have hl : (_root_.Algebra.lmul F _ s).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree
    have hp : aeval s (minpoly F (L s)) = 0 := by
      apply L.injective
      rw [← aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [aeval_algHom_apply, hp, map_zero]
  let : IsSemisimpleRing T := isSemisimpleRing_centralizer_of_isSemisimple hl
  obtain ⟨_, hc, hn⟩ := kpJordan_factors x
  let u : T := ⟨(kpUnipotentPart x).val, (Subalgebra.mem_centralizer_iff F).mpr
    (by rintro y (rfl : y = s); exact congrArg Units.val hc.eq)⟩
  have hu : IsNilpotent (u - 1) := by
    obtain ⟨m, hm⟩ := hn
    exact ⟨m, Subtype.ext (by rw [Subalgebra.coe_pow]; exact hm)⟩
  obtain ⟨a, ha⟩ := unipotent_pow_conjugate F hu n
  refine ⟨Units.map T.val.toMonoidHom a, Units.ext ?_, Units.ext ?_⟩
  · exact (Subalgebra.mem_centralizer_iff F).mp a.val.property s (Set.mem_singleton _)
  · have he := congrArg T.val ha
    rw [map_mul, map_mul, map_pow] at he
    exact he

/-- Conjugate the unipotent part to its power within the Levi centralizer of
the semisimple part. -/
theorem kpLeviUnipotent_pow_conjugate (B : GeneralLinear.BlockShape r) (x : B.Levi F)
    (n : ℕ) [NeZero n] :
    ∃ a : B.Levi F, Commute (kpLeviSemisimple B x) a ∧
      a * (fun i => kpUnipotentPart (x i)) = (fun i => kpUnipotentPart (x i)) ^ n * a := by
  choose a ha hb using fun i => kpUnipotentPart_pow_conjugate (x i) n
  exact ⟨a, funext (fun i => (ha i).eq), funext hb⟩

end Langlands.KazhdanPatterson
