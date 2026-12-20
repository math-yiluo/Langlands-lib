import Langlands.Endoscopy.Real.ProductCMCharacter
import Langlands.Global.AdelicFunctoriality.UniquePlaceCompletion

/-! # A ramified CM axis from a radicand of odd order -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.CompletionPadic Global.AdelicFunctoriality Global.CMHalfWeight
  Global.Harris.CMFiniteRealCharacterExtension ClassFieldTheory.Global IsDedekindDomain
open NumberField (IsCMField IsTotallyReal)
open Algebra (IsQuadraticExtension)
open scoped NumberField Global.AdelicFunctoriality.FiniteExtension

universe u v
variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Field E] [NumberField E]
  [Algebra K E] {p : FinitePlace K}

/-- Order on the base after completing and extending scalars. -/
theorem order_inclusion (p : FinitePlace K) (q : FinitePlace E) [q.asIdeal.LiesOver p.asIdeal]
    (x : (FiniteCompletion K p)ˣ) :
    (topologicalData q).ord (completionUnitInclusion p q x) =
      (q.asIdeal.ramificationIdx (𝓞 K) : ℤ) * (topologicalData p).ord x := by
  unfold PadicField.TopologicalData.ord
  rw [FiniteExtension.topologicalData_discreteValuation,
    FiniteExtension.topologicalData_discreteValuation]
  change -WithZero.log (Valued.v (FiniteExtension.completionMap p q x)) = _
  rw [FiniteExtension.valuation_completionMap, WithZero.log_pow, nsmul_eq_mul, mul_neg]

/-- A square root in the extension with radicand of odd order on the base. -/
structure Radical (E : Type v) [Field E] [NumberField E] [Algebra K E] (p : FinitePlace K) where
  a : Kˣ
  b : Eˣ
  square : (b : E) ^ 2 = algebraMap K E a
  odd : Odd ((topologicalData p).ord (algebraMap K (FiniteCompletion K p) a))

namespace Radical

variable (R : Radical E p) (q : FinitePlacesAbove E p)

theorem order_eq :
    let d := (topologicalData q.1).ord (finiteIdeleProjection E q.1 (diagonalUnits E R.b))
    d + d = (q.1.asIdeal.ramificationIdx (𝓞 K) : ℤ) *
      (topologicalData p).ord (algebraMap K (FiniteCompletion K p) R.a) := by
  let y := finiteIdeleProjection E q.1 (diagonalUnits E R.b)
  have h : (y : FiniteCompletion E q.1) * (y : FiniteCompletion E q.1) =
      completionUnitInclusion p q.1 (finiteIdeleProjection K p (diagonalUnits K R.a)) := by
    change algebraMap E (FiniteCompletion E q.1) R.b * algebraMap E (FiniteCompletion E q.1) R.b =
      FiniteExtension.completionMap p q.1 (algebraMap K (FiniteCompletion K p) R.a)
    rw [← sq, ← map_pow, R.square, FiniteExtension.completionMap_coe]
  exact ((topologicalData q.1).ord_mul y.ne_zero y.ne_zero).symm.trans
    ((congrArg (topologicalData q.1).ord h).trans (order_inclusion p q.1 _))

variable [IsQuadraticExtension K E]

include R in
theorem ramification : q.1.asIdeal.ramificationIdx (𝓞 K) = 2 ∧
    Module.finrank (FiniteCompletion K p) (FiniteCompletion E q.1) = 2 := by
  have hsum := finiteLocalDegree_sum (L := E) p
  rw [IsQuadraticExtension.finrank_eq_two] at hsum
  have hd := (Finset.single_le_sum (f := fun r : FinitePlacesAbove E p =>
    Module.finrank (FiniteCompletion K p) (FiniteCompletion E r.1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)).trans_eq hsum
  have he := q.1.asIdeal.ramificationIdx_pos (𝓞 K)
  have hne : q.1.asIdeal.ramificationIdx (𝓞 K) ≠ 1 := by
    intro h
    have ho := R.order_eq q
    rw [h, Nat.cast_one, one_mul] at ho
    obtain ⟨k, hk⟩ := R.odd
    dsimp at ho
    omega
  have hpos : 0 < Module.finrank (FiniteCompletion K p) (FiniteCompletion E q.1) :=
    Module.finrank_pos
  have hle := Nat.le_of_dvd hpos (show q.1.asIdeal.ramificationIdx (𝓞 K) ∣
      Module.finrank (FiniteCompletion K p) (FiniteCompletion E q.1) by
    rw [localDegree_eq]; exact dvd_mul_right _ _)
  omega

theorem odd_above : Odd ((topologicalData q.1).ord
    (finiteIdeleProjection E q.1 (diagonalUnits E R.b))) := by
  have h := R.order_eq q
  rw [(R.ramification q).1, Nat.cast_ofNat, two_mul] at h
  dsimp at h
  rw [show (topologicalData q.1).ord (finiteIdeleProjection E q.1 (diagonalUnits E R.b)) =
    (topologicalData p).ord (algebraMap K (FiniteCompletion K p) R.a) by omega]
  exact R.odd

end Radical

variable [IsTotallyReal K] [IsCMField E] [IsQuadraticExtension K E]

/-- The arithmetic CM involution over the specified real base. -/
def conjugation (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsTotallyReal K] [IsCMField E] [IsQuadraticExtension K E] : E ≃ₐ[K] E where
  __ := (IsCMField.complexConj E).toRingEquiv
  commutes' x := IsCMField.complexConj_apply_eq_self E
    (NumberField.CMExtension.equivMaximalRealSubfield K E x)

theorem aut_pair (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsTotallyReal K] [IsCMField E] [IsQuadraticExtension K E]
    [Fintype (E ≃ₐ[K] E)] :
    (Finset.univ : Finset (E ≃ₐ[K] E)) = {1, conjugation K E} := by
  have hne : (1 : E ≃ₐ[K] E) ≠ conjugation K E := by
    intro h
    apply IsCMField.complexConj_ne_one E
    exact AlgEquiv.ext (fun x => DFunLike.congr_fun h.symm x)
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Finset.card_pair hne, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, IsQuadraticExtension.finrank_eq_two]

variable (K) in
theorem fixed_iff (x : Ideles E) : ideleConj x = x ↔
    ∃ y : Ideles K, ideleInclusion y = x := by
  let : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite _
  rw [← (ideleGaloisDescent K E).2 x]
  refine ⟨fun h σ => ?_, fun h => h (conjugation K E)⟩
  have hσ := Finset.mem_univ σ
  rw [aut_pair, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · change ideleEquiv (RingEquiv.refl E) x = x
    rw [ideleEquiv_refl]; rfl
  · exact h

namespace Radical

variable (R : Radical E p) (q : FinitePlacesAbove E p)

include R in
theorem even_of_fixed (x : Ideles E) (hx : ideleConj x = x) :
    Even ((topologicalData q.1).ord (finiteIdeleProjection E q.1 x)) := by
  obtain ⟨y, rfl⟩ := (fixed_iff K x).mp hx
  have hi : finiteIdeleProjection E q.1 (ideleInclusion y) =
      completionUnitInclusion p q.1 (finiteIdeleProjection K p y) :=
    ideleCoordinate_ideleInclusion p q.1 y
  rw [hi, order_inclusion, (R.ramification q).1, Nat.cast_ofNat, two_mul]
  exact ⟨_, rfl⟩

theorem anti : conjugationRatio R.b = -1 := by
  have hsq : conjugationRatio R.b ^ 2 = 1 := by
    unfold conjugationRatio
    rw [div_pow, div_eq_one, ← map_pow]
    apply Units.ext
    change (R.b : E) ^ 2 = conjugation K E ((R.b : E) ^ 2)
    rw [R.square, AlgEquiv.commutes]
  have heq : (conjugationRatio R.b : E) ^ 2 = 1 := congrArg Units.val hsq
  apply Units.ext
  refine (sq_eq_one_iff.mp heq).resolve_left ?_
  intro hv
  have h : conjugationRatio R.b = 1 := Units.ext hv
  have hr := ideleConjugationRatio_diagonal R.b
  rw [h, map_one] at hr
  have he := R.even_of_fixed (placeAbove E p) _ (div_eq_one.mp hr).symm
  exact (Int.not_even_iff_odd.mpr (R.odd_above (placeAbove E p))) he

omit [IsTotallyReal K] [IsCMField E] in
include R in
theorem unique (q' : FinitePlacesAbove E p) : q' = q :=
  (subsingleton_finitePlacesAbove_of_degree_two p q (R.ramification q).2).elim q' q

/-- The canonical choice above the odd-order place. The place is unique,
and the square root is automatically anti-invariant. -/
def axis : Axis E where
  w := (placeAbove E p).1
  fixed := finitePlaceEquiv_eq_of_unique _ (R.unique (placeAbove E p)) (conjugation K E)
  b := R.b
  anti := R.anti
  odd := R.odd_above _
  even x hx := R.even_of_fixed _ x (div_eq_one.mp hx).symm

theorem liesOver : R.axis.w.asIdeal.LiesOver p.asIdeal := (placeAbove E p).2

end Radical

end Langlands.Endoscopy.Real.ProductGlobalization.CM
