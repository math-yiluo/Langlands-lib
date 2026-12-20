import Langlands.Endoscopy.Real.ProductCMTorsion
import Langlands.Global.Arithmetic.TotallyComplexQuadraticDisjoint
import Langlands.Global.Arithmetic.KummerRadical

/-! # CM fields for the orthogonal planes with prescribed splitting -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.CompletionPadic Global.AdelicFunctoriality ClassFieldTheory.Global
  IsDedekindDomain Filter
open NumberField (IsCMField IsTotallyReal IsTotallyComplex)
open Algebra (IsQuadraticExtension)
open scoped Global.AdelicFunctoriality.FiniteExtension

universe u
variable {K : Type u} [Field K] [NumberField K]

theorem fresh_prime (S : Finset (FinitePlace K)) :
    ∃ p : FinitePlace K, residuePrime p ∉ S.image residuePrime := by
  let : Infinite (FinitePlace ℚ) := numberField_finitePlaces_infinite ℚ
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (S.image rationalPlace)
  let p := placeAbove K v
  refine ⟨p.1, ?_⟩
  intro h
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
  have hq : rationalPlace r = rationalPlace p.1 :=
    Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext he)
  have hvp : rationalPlace p.1 = v := HeightOneSpectrum.ext
    (Ideal.over_def p.1.asIdeal v.asIdeal).symm
  exact hv (Finset.mem_image.mpr ⟨r, hr, hq.trans hvp⟩)

private theorem square_neighborhood (v : FinitePlace K) :
    (interior (Set.range (fun x : FiniteCompletion K v => x ^ 2))).Nonempty := by
  let : NontriviallyNormedField (FiniteCompletion K v) :=
    Valued.toNontriviallyNormedField (FiniteCompletion K v) (WithZero (Multiplicative ℤ))
  let : CharZero (FiniteCompletion K v) :=
    charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K v)).injective
  have h := hasStrictDerivAt_pow 2 (1 : FiniteCompletion K v)
  have hmap := h.map_nhds_eq (by norm_num)
  refine ⟨1, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [one_pow] at hmap
  rw [← hmap]
  exact Filter.range_mem_map

private theorem order_neighborhood (v : FinitePlace K) :
    ∃ U : Set (FiniteCompletion K v), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, (topologicalData v).ord x = 1 := by
  obtain ⟨π, hπ⟩ := exists_unitsExponent_eq_neg_one v
  refine ⟨Metric.ball (π : FiniteCompletion K v) ‖(π : FiniteCompletion K v)‖, Metric.isOpen_ball,
    ⟨_, Metric.mem_ball_self (norm_pos_iff.mpr π.ne_zero)⟩, ?_⟩
  intro x hx
  unfold PadicField.TopologicalData.ord
  rw [FiniteExtension.topologicalData_discreteValuation, valuation_eq_on_uniformizer_ball v π x hx,
    valued_units, hπ, WithZero.log_exp, neg_neg]

variable [IsTotallyReal K]

/-- A quadratic CM extension with the finite primes used for the sign correction
and the torsion bound. -/
structure AuxiliaryField (K : Type u) [Field K] [NumberField K] where
  E : Type u
  [field : Field E]
  [numberField : NumberField E]
  [algebra : Algebra K E]
  [quadratic : IsQuadraticExtension K E]
  [cm : IsCMField E]
  p : FinitePlace K
  radical : Radical E p
  second : SecondPrime E p

namespace AuxiliaryField

attribute [instance] field numberField algebra quadratic cm

variable (L : AuxiliaryField K)

theorem torsion_eq_two : NumberField.Units.torsionOrder L.E = 2 :=
  L.radical.torsion_eq_two L.second

omit [IsTotallyReal K] in
def Split (v : FinitePlace K) : Prop :=
  ∀ q : FinitePlacesAbove L.E v, Module.finrank (FiniteCompletion K v) (FiniteCompletion L.E q.1) = 1

theorem split_of_square (v : FinitePlace K) (x : FiniteCompletion K v)
    (hx : x ^ 2 = algebraMap K (FiniteCompletion K v) L.radical.a) : L.Split v := by
  let b := (L.radical.b : L.E)
  have hgen : Algebra.adjoin K {b} = ⊤ := by
    apply IntermediateField.adjoin_eq_top_iff.mp
    apply (IntermediateField.isSimpleOrder_of_finrank_prime K L.E
      (by rw [IsQuadraticExtension.finrank_eq_two]; exact Nat.prime_two)).eq_bot_or_eq_top _ |>.resolve_left
    intro hb
    have hmem := IntermediateField.mem_adjoin_simple_self K b
    rw [hb, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hc : IsCMField.complexConj L.E b = b := by
      rw [← ha]
      exact (conjugation K L.E).commutes a
    have ho := L.radical.anti
    rw [CMHalfWeight.conjugationRatio, show Units.mapEquiv (IsCMField.complexConj L.E).toMulEquiv
      L.radical.b = L.radical.b from Units.ext hc, div_self'] at ho
    have hbad : (1 : L.E) = -1 := congrArg Units.val ho
    norm_num at hbad
  intro q
  exact Arithmetic.KummerRadical.finrank_adicCompletion_eq_one
    (IsPrimitiveRoot.neg_one (R := K) 0 (by decide)) hgen L.radical.square v q.1 hx

/-- Impose splitting at a prescribed finite set and reserve two new residue
characteristics for ramification. -/
theorem exists_split (S : Finset (FinitePlace K)) :
    ∃ L : AuxiliaryField K, ∀ v ∈ S, L.Split v := by
  obtain ⟨p, hp⟩ := fresh_prime S
  obtain ⟨q, hq⟩ := fresh_prime (insert p S)
  have hpS : p ∉ S := fun h => hp (Finset.mem_image_of_mem _ h)
  have hqS : q ∉ S := fun h => hq (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem h))
  have hpq : residuePrime p ≠ residuePrime q := fun h =>
    hq (Finset.mem_image.mpr ⟨p, Finset.mem_insert_self .., h⟩)
  choose V ho hn hv using order_neighborhood (K := K)
  let U (v : FinitePlace K) := if v ∈ S then
    interior (Set.range (fun x : FiniteCompletion K v => x ^ 2)) else V v
  let D := (⊥ : IntermediateField K (SeparableClosure K))
  obtain ⟨a, ha, M, r, hfin, _, hdeg, hcomplex, _, hr⟩ :=
    exists_totallyComplex_quadratic_disjoint_with_root D (insert p (insert q S)) U
      (by intro v _; unfold U; split; exact isOpen_interior; exact ho v)
      (by intro v _; unfold U; split; exact square_neighborhood v; exact hn v)
  let : FiniteDimensional K M := hfin
  let : NumberField M := NumberField.of_module_finite K M
  let : IsQuadraticExtension K M := ⟨hdeg⟩
  let : IsTotallyComplex M := hcomplex
  let : IsCMField M := IsCMField.ofCMExtension K M
  have ha₁ := ha p (Finset.mem_insert_self ..)
  have ha₂ := ha q (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  rw [show U p = V p from ite_eq_right hpS] at ha₁
  rw [show U q = V q from ite_eq_right hqS] at ha₂
  have op := hv p _ ha₁
  have oq := hv q _ ha₂
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, PadicField.TopologicalData.ord] at op
  have hr0 : r ≠ 0 := by
    intro h
    exact ha0 ((algebraMap K M).injective (by rw [map_zero, ← hr, h]; norm_num))
  let R : Radical M p := ⟨Units.mk0 a ha0, Units.mk0 r hr0, hr, op.symm ▸ odd_one⟩
  let R' : Radical M q := ⟨Units.mk0 a ha0, Units.mk0 r hr0, hr, oq.symm ▸ odd_one⟩
  let L : AuxiliaryField K := { E := M, p := p, radical := R, second := ⟨q, hpq, R'⟩ }
  refine ⟨L, fun v h => ?_⟩
  have hx := ha v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  unfold U at hx
  rw [ite_eq_left h] at hx
  obtain ⟨x, hx⟩ := interior_subset hx
  exact L.split_of_square v x hx

end AuxiliaryField
end Langlands.Endoscopy.Real.ProductGlobalization.CM
