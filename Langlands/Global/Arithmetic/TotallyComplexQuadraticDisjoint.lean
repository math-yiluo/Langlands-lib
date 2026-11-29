import Langlands.Global.Arithmetic.QuadraticCompletionDegrees
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.GlobalPlaceTopologyFacts
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Galois.Basic

/-! # Totally imaginary quadratic fields disjoint from a specified finite extension -/

noncomputable section

open Polynomial NumberField IsDedekindDomain IntermediateField
open Langlands.ClassFieldTheory.Global
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Global

open AdelicFunctoriality

universe u

variable {F : Type u} [Field F] [NumberField F]

theorem valuation_eq_on_uniformizer_ball (v : FinitePlace F)
    (π : (FiniteCompletion F v)ˣ) (x : FiniteCompletion F v)
    (hx : x ∈ Metric.ball (π : FiniteCompletion F v) ‖(π : FiniteCompletion F v)‖) :
    Valued.v x = Valued.v (π : FiniteCompletion F v) := by
  apply Valuation.map_eq_of_sub_lt
  apply (Valued.toNormedField.norm_lt_iff).mp
  simpa only [Metric.mem_ball, dist_eq_norm] using hx

theorem sq_ne_of_odd_valuation (w : FinitePlace F) {x a : FiniteCompletion F w}
    {n : ℤ} (ha : Valued.v a = WithZero.exp n) (hn : Odd n) : x ^ 2 ≠ a := by
  intro hx
  have hxv : Valued.v (x ^ 2) = WithZero.exp n := by rwa [hx]
  have hx0 : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), map_zero] at hxv
    exact WithZero.exp_ne_zero hxv.symm
  let y : (FiniteCompletion F w)ˣ := Units.mk0 x hx0
  have he : Valued.v ((y ^ 2 : (FiniteCompletion F w)ˣ) : FiniteCompletion F w) =
      WithZero.exp n := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, y] using hxv
  have hem := WithZero.exp_injective ((valued_units w (y ^ 2)).symm.trans he)
  rw [map_pow, toAdd_pow, nsmul_eq_mul] at hem
  obtain ⟨k, hk⟩ := hn
  omega

private theorem totallyComplex_of_sq_near_neg_one {Q : Type u} [Field Q] [Algebra F Q]
    [NumberField Q] {a : F} (h : ∀ w : InfinitePlace F, ‖algebraMap F w.Completion a + 1‖ < 1)
    (r : Q) (hr : r ^ 2 = algebraMap F Q a) : IsTotallyComplex Q := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mp fun hw => ?_⟩
  let v := w.comap (algebraMap F Q)
  let e := InfinitePlace.Completion.extensionEmbedding v
  have hv : ‖v.embedding (a + 1)‖ < 1 := by
    have hv := h v
    rw [← map_one (algebraMap F v.Completion), ← map_add] at hv
    rwa [← extensionEmbedding_algebraMap v,
      (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero e)]
  have hw' : ‖w.embedding (algebraMap F Q (a + 1))‖ < 1 := by
    rw [w.norm_embedding_eq]
    rwa [v.norm_embedding_eq] at hv
  rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.norm_real, map_add, map_one,
    ← hr] at hw'
  simp only [map_add, map_pow, map_one, Real.norm_eq_abs] at hw'
  rw [abs_of_nonneg (by positivity)] at hw'
  linarith [sq_nonneg (w.embedding_of_isReal hw r)]

/-- Prescribe open conditions at finitely many places for the radicand of a
quadratic extension, while making that extension totally imaginary and
linearly disjoint from a specified finite extension. -/
theorem exists_totallyComplex_quadratic_disjoint_with_root
    (D : IntermediateField F (SeparableClosure F)) [FiniteDimensional F D]
    (S : Finset (FinitePlace F)) (U : ∀ v : FinitePlace F, Set (FiniteCompletion F v))
    (hU : ∀ v ∈ S, IsOpen (U v)) (hUne : ∀ v ∈ S, (U v).Nonempty) :
    ∃ a : F, (∀ v ∈ S, algebraMap F (FiniteCompletion F v) a ∈ U v) ∧
      ∃ (Q : IntermediateField F (SeparableClosure F)) (r : Q),
        FiniteDimensional F Q ∧ IsGalois F Q ∧ Module.finrank F Q = 2 ∧
        IsTotallyComplex Q ∧ Q.LinearDisjoint D ∧ r ^ 2 = algebraMap F Q a := by
  classical
  let : NumberField D := NumberField.of_module_finite F D
  let : Infinite (FinitePlace F) := numberField_finitePlaces_infinite F
  have hram := eventually_ramificationIdx_eq_one F D
  let T := (Filter.eventually_cofinite.mp hram).toFinset
  obtain ⟨v, hvT⟩ := Infinite.exists_notMem_finset (S ∪ T)
  have hvS : v ∉ S := fun hv => hvT (Finset.mem_union_left _ hv)
  have hv : ∀ w : FinitePlace D, w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    by_contra! hbad
    apply hvT
    exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr (by simpa using hbad))
  obtain ⟨π, hπ⟩ := exists_unitsExponent_eq_neg_one v
  let B := Metric.ball (π : FiniteCompletion F v) ‖(π : FiniteCompletion F v)‖
  let V (w : FinitePlace F) : Set (FiniteCompletion F w) :=
    if h : w = v then h.symm ▸ B else U w
  have hV : ∀ w : (insert v S : Finset (FinitePlace F)), IsOpen (V w.val) := by
    rintro ⟨w, hw⟩
    by_cases he : w = v
    · subst w
      simpa only [V, dite_true] using (Metric.isOpen_ball (x := (π : FiniteCompletion F v)))
    · simpa only [V, dite_eq_right he] using hU w ((Finset.mem_insert.mp hw).resolve_left he)
  have hVne : ∀ w : (insert v S : Finset (FinitePlace F)), (V w.val).Nonempty := by
    rintro ⟨w, hw⟩
    by_cases he : w = v
    · subst w
      exact ⟨π, by simpa only [V, dite_true] using
        (Metric.mem_ball_self (norm_pos_iff.mpr π.ne_zero))⟩
    · simpa only [V, dite_eq_right he] using hUne w ((Finset.mem_insert.mp hw).resolve_left he)
  obtain ⟨a, haV, hai⟩ := exists_algebraMap_mem_open (insert v S) (fun w => V w.val) hV hVne
    (fun w => Metric.ball (-1 : w.Completion) 1) (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨_, Metric.mem_ball_self zero_lt_one⟩)
  have ha : ∀ w ∈ S, algebraMap F (FiniteCompletion F w) a ∈ U w := fun w hw => by
    have hne : w ≠ v := fun h => hvS (h ▸ hw)
    simpa only [V, dite_eq_right hne] using haV ⟨w, Finset.mem_insert_of_mem hw⟩
  have hav : Valued.v (algebraMap F (FiniteCompletion F v) a) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_eq_on_uniformizer_ball v π _ (by
      simpa only [V, dite_true] using haV ⟨v, Finset.mem_insert_self v S⟩), valued_units, hπ]
  have haD : ∀ x : D, x ^ 2 ≠ algebraMap F D a := by
    intro x hx
    let w := placeAbove D v
    let : w.val.asIdeal.LiesOver v.asIdeal := w.property
    let f := FiniteExtension.completionMap v w.val
    have hval : Valued.v (f (algebraMap F (FiniteCompletion F v) a)) =
        WithZero.exp (-1 : ℤ) := by
      rw [FiniteExtension.valuation_completionMap, hv w.val w.property, pow_one, hav]
    apply sq_ne_of_odd_valuation w.val hval (by decide : Odd (-1 : ℤ))
      (x := algebraMap D (FiniteCompletion D w.val) x)
    rw [← map_pow, hx, FiniteExtension.completionMap_coe]
  have haF : ∀ x : F, x ^ 2 ≠ a := fun x hx => haD (algebraMap F D x) (by rw [← map_pow, hx])
  let p : F[X] := X ^ 2 - C a
  have hp : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two haF
  let : Fact (Irreducible p) := ⟨hp⟩
  let E := AdjoinRoot p
  let : FiniteDimensional F E := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let l : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let z : SeparableClosure F := l (AdjoinRoot.root p)
  have hz : z ^ 2 = algebraMap F (SeparableClosure F) a := by
    have h := AdjoinRoot.eval₂_root p
    change p.eval₂ (algebraMap F E) (AdjoinRoot.root p) = 0 at h
    have hr : (AdjoinRoot.root p) ^ 2 = algebraMap F E a := by simpa [p, sub_eq_zero] using h
    rw [← map_pow, hr, l.commutes]
  let Q := F⟮z⟯
  let r : Q := ⟨z, mem_adjoin_simple_self F z⟩
  have hr : r ^ 2 = algebraMap F Q a := Subtype.ext hz
  have hz0 : aeval z p = 0 := by simp [p, hz]
  have hi : IsIntegral F z := ⟨p, monic_X_pow_sub_C a two_ne_zero, hz0⟩
  have hdeg : Module.finrank F Q = 2 := by
    rw [IntermediateField.adjoin.finrank hi,
      ← minpoly.eq_of_irreducible_of_monic hp hz0 (monic_X_pow_sub_C a two_ne_zero),
      natDegree_X_pow_sub_C]
  let : Algebra.IsQuadraticExtension F Q := ⟨hdeg⟩
  let : NumberField Q := NumberField.of_module_finite F Q
  have htc := totallyComplex_of_sq_near_neg_one (fun w => by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hai w) r hr
  have hle : ¬ Q ≤ D := by
    intro hle
    exact haD (inclusion hle r) (by rw [← map_pow, hr, (inclusion hle).commutes])
  have hdisj : Q.LinearDisjoint D := by
    apply LinearDisjoint.of_inf_eq_bot
    have hd := finrank_dvd_of_le_right (inf_le_left : Q ⊓ D ≤ Q)
    rw [hdeg] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact finrank_eq_one_iff.mp h1
    · exact False.elim (hle (by
        rw [← eq_of_le_of_finrank_eq inf_le_left (h2.trans hdeg.symm)]
        exact inf_le_right))
  exact ⟨a, ha, Q, r, inferInstance, inferInstance, hdeg, htc, hdisj, hr⟩

end Langlands.Global
