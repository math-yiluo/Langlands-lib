import Langlands.BaseChange.CyclicNormLemma
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Parameters
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Polynomial

/-! Closed conjugacy orbits for units with a separable annihilating polynomial. -/

noncomputable section

open Filter Finset Polynomial Set Topology
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.BaseChange

section Units

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private def geometricSum (a b : A) (n : ℕ) : A :=
  ∑ i ∈ range n, a ^ i * b ^ (n - 1 - i)

private theorem mul_geometricSum_sub (a b : A) (n : ℕ) :
    a * geometricSum a b n - geometricSum a b n * b = a ^ n - b ^ n := by
  induction n with
  | zero => simp [geometricSum]
  | succ n ih =>
    have hs : geometricSum a b (n + 1) = geometricSum a b n * b + a ^ n := by
      unfold geometricSum
      rw [sum_range_succ, sum_mul]
      simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ, mul_assoc]
    rw [hs, pow_succ' a, pow_succ b]
    calc
      _ = (a * geometricSum a b n - geometricSum a b n * b) * b +
          a * a ^ n - a ^ n * b := by noncomm_ring
      _ = _ := by rw [ih]; noncomm_ring

private def dividedDifference (P : F[X]) (a b : A) : A :=
  ∑ n ∈ P.support, P.coeff n • geometricSum a b n

private theorem dividedDifference_self (P : F[X]) (a : A) :
    dividedDifference P a a = aeval a P.derivative := by
  rw [dividedDifference, derivative_apply, Polynomial.sum, map_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [geometricSum, geom_sum₂_self, aeval_C, map_pow, aeval_X,
    Algebra.smul_def, map_mul, map_natCast, mul_assoc]

private theorem mul_dividedDifference_sub (P : F[X]) (a b : A) :
    a * dividedDifference P a b - dividedDifference P a b * b = aeval a P - aeval b P := by
  unfold dividedDifference
  simp only [mul_sum, sum_mul, ← sum_sub_distrib, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, mul_geometricSum_sub]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Algebra.smul_def,
    mul_sub, sum_sub_distrib]

/-- Evaluation commutes with conjugation by a unit. -/
theorem aeval_unit_conj (P : F[X]) (x : A) (a : Aˣ) :
    aeval ((a⁻¹ : Aˣ).val * x * a.val) P = (a⁻¹ : Aˣ).val * aeval x P * a.val := by
  let e : A →ₐ[F] A :=
    { MulSemiringAction.toRingHom (ConjAct Aˣ) A (ConjAct.toConjAct a⁻¹) with
      commutes' := fun r => by
        change (a⁻¹ : Aˣ).val * algebraMap F A r * a.val = algebraMap F A r
        rw [← Algebra.commutes r ((a⁻¹ : Aˣ).val), mul_assoc, Units.inv_mul, mul_one] }
  exact aeval_algHom_apply e x P

private theorem isUnit_aeval_derivative (P : F[X]) (hP : P.Separable) (b : A)
    (hb : aeval b P = 0) : IsUnit (aeval b P.derivative) := by
  obtain ⟨U, V, h⟩ := hP
  have hbezout := congrArg (aeval b) h
  simp only [map_add, map_mul, hb, mul_zero, zero_add, map_one] at hbezout
  refine ⟨⟨_, aeval b V, ?_, hbezout⟩, rfl⟩
  rw [← map_mul, mul_comm, map_mul, hbezout]

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

/-- A unit annihilated by a separable polynomial has a closed conjugacy class whenever
units form an open subset of the algebra. -/
theorem isClosed_range_unitConj_of_separable (hu : IsOpen (Set.range (Units.val : Aˣ → A)))
    (a : Aˣ) (P : F[X]) (hP : P.Separable) (ha : aeval a.val P = 0) :
    IsClosed (Set.range fun g : Aˣ => g⁻¹ * a * g) := by
  let orbit := Set.range fun g : Aˣ => g⁻¹ * a * g
  let zeroLocus := {b : Aˣ | aeval b.val P = 0}
  have hz : IsClosed zeroLocus := isClosed_eq
    (P.continuous_aeval.comp Units.continuous_val) continuous_const
  have ho : orbit ⊆ zeroLocus := by
    rintro b ⟨g, rfl⟩
    change aeval ((g⁻¹ : Aˣ).val * a.val * g.val) P = 0
    rw [aeval_unit_conj, ha, mul_zero, zero_mul]
  apply isClosed_of_closure_subset
  intro b hb
  have hb' : aeval b.val P = 0 := (closure_minimal ho hz) hb
  have hc : Continuous (fun x : Aˣ => dividedDifference P x.val b.val) := by
    simp only [dividedDifference, geometricSum, Algebra.smul_def]
    refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
    exact continuous_finsetSum _ fun i _ => (Units.continuous_val.pow i).mul continuous_const
  have hunit : dividedDifference P b.val b.val ∈ Set.range (Units.val : Aˣ → A) := by
    rw [dividedDifference_self]
    exact isUnit_aeval_derivative P hP b.val hb'
  have hnear := hc.continuousAt.eventually (hu.mem_nhds hunit)
  obtain ⟨x, ⟨g, rfl⟩, ⟨t, ht⟩⟩ :=
    ((mem_closure_iff_frequently.mp hb).and_eventually hnear).exists
  refine ⟨g * t, ?_⟩
  have he := mul_dividedDifference_sub P (g⁻¹ * a * g : Aˣ).val b.val
  rw [ho ⟨g, rfl⟩, hb', sub_zero, ← ht, sub_eq_zero] at he
  have hcomm : (g⁻¹ * a * g) * t = t * b := Units.ext he
  calc (g * t)⁻¹ * a * (g * t) = t⁻¹ * ((g⁻¹ * a * g) * t) := by group
    _ = b := by rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]

end Units

section Cyclic

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]
  [TopologicalSpace F] [TopologicalSpace R] [IsTopologicalRing R] [IsModuleTopology F R]
  {n l : ℕ} {σ : R ≃ₐ[F] R}

/-- Over a cyclic algebra the twisted orbit is the inverse image of the conjugacy class
of the cyclic norm. -/
theorem isClosed_range_cyclicTwistedConj_of_closedNorm (hσ : IsCyclicAlgebra σ l)
    (δ : GeneralLinear n R)
    (hN : IsClosed (Set.range fun g : GeneralLinear n R => g⁻¹ * cyclicNorm σ l δ * g)) :
    IsClosed (Set.range fun g : GeneralLinear n R => g⁻¹ * δ * entrywiseAut σ n g) := by
  have heq : Set.range (fun g : GeneralLinear n R => g⁻¹ * δ * entrywiseAut σ n g) =
      (fun d => cyclicNorm σ l d) ⁻¹'
        (Set.range fun g : GeneralLinear n R => g⁻¹ * cyclicNorm σ l δ * g) := by
    ext d
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g, ?_⟩
      change g⁻¹ * cyclicNorm σ l δ * g =
        cyclicNorm σ l (g⁻¹ * δ * entrywiseAut σ n g)
      rw [cyclicNorm_twistedConj, hσ.pow_eq_one, entrywiseAut_one_apply]
    · rintro ⟨g, hg⟩
      exact (cyclicNormLemma F R σ l n hσ).2.2 δ d ⟨g, hg⟩
  rw [heq]
  exact hN.preimage (SigmaLiftCharacterIdentity.continuous_cyclicNorm σ l)

end Cyclic

/-- The units of a matrix algebra over a finite topological algebra form an open set. -/
theorem isOpen_range_matrixUnits (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F]
    [TopologicalSpace R] [IsModuleTopology F R] [Module.Finite F R] (n : ℕ) :
    IsOpen (Set.range (Units.val : (Matrix (Fin n) (Fin n) R)ˣ → Matrix (Fin n) (Fin n) R)) := by
  have : Module.Finite F (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (Module.Finite F (Fin n → Fin n → R))
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → R))
  exact (finiteAlgebra_isOpenEmbedding_unitsVal (F := F)).isOpen_range

/-- In product coordinates, a map that acts componentwise has closed range
if each component has closed range. -/
theorem isClosed_range_of_pi_prod_coordinates {ι X H : Type*} {G : ι → Type*}
    [TopologicalSpace X] [TopologicalSpace H] [∀ i, TopologicalSpace (G i)]
    (e : X ≃ₜ ((∀ i, G i) × H)) (f : X → X) (a : ∀ i, G i → G i) (b : H → H)
    (he : ∀ x, e (f x) = Prod.map (Pi.map a) b (e x))
    (ha : ∀ i, IsClosed (Set.range (a i))) (hb : IsClosed (Set.range b)) :
    IsClosed (Set.range f) := by
  rw [e.isClosedEmbedding.isClosed_iff_image_isClosed, ← Set.range_comp,
    show ⇑e ∘ f = Prod.map (Pi.map a) b ∘ ⇑e from funext he, e.surjective.range_comp,
    Set.range_prodMap, Set.range_piMap]
  exact (isClosed_set_pi fun i _ => ha i).prod hb

end Langlands.BaseChange
