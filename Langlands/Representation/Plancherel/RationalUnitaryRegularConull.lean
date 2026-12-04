import Langlands.Representation.Plancherel.RationalUnitaryNonvanishing
import Langlands.Representation.Plancherel.ContinuedIntertwiningScalar
import Langlands.Representation.Plancherel.RationalOperatorContinuationAlgebra
import Langlands.Representation.Plancherel.DiscreteSeriesOrbitMeasure
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Perfect

/-! # Conull regular loci on actual unitary character groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Plancherel

/-- A nonzero Laurent polynomial vanishes on a null set of a finite product
of circles with a nonatomic product measure. -/
theorem ae_finiteLaurentEvaluation_circle_ne_zero
    (meas : Measure Circle) [SigmaFinite meas] [NullSingletonClass meas]
    {n : ℕ} (p : AddMonoidAlgebra ℂ (Fin n → ℤ)) (hp : p ≠ 0) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n => meas),
      finiteLaurentEvaluation (fun i => Circle.toUnits (z i)) p ≠ 0 := by
  induction n with
  | zero =>
    refine ae_of_all _ ?_
    intro z hz
    have h : (fun i => Circle.toUnits (z i)) = fun i => Fin.elim0 i :=
      funext fun i => Fin.elim0 i
    rw [h, finiteLaurentEvaluation_empty] at hz
    exact hp ((AddMonoidAlgebra.uniqueRingEquiv (R := ℂ) (Fin 0 → ℤ)).injective
      (hz.trans (map_zero _).symm))
  | succ n ih =>
    let e := finiteLaurentSuccessorEquiv ℂ n
    obtain ⟨k, q, hq⟩ := LaurentPolynomial.exists_T_pow (e p)
    have hq₀ : q ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hq
      have he : e p = 0 :=
        (LaurentPolynomial.isUnit_T (k : ℤ)).mul_left_eq_zero.mp hq.symm
      exact hp (e.injective (he.trans (map_zero e).symm))
    have hcoeff : q.coeff q.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq₀
    let f (z : Fin (n + 1) → Circle) := finiteLaurentEvaluation (fun i => Circle.toUnits (z i)) p
    have hcons : Continuous
        (fun w : Circle × (Fin n → Circle) => (Fin.cons w.1 w.2 : Fin (n + 1) → Circle)) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hs : MeasurableSet {w : Circle × (Fin n → Circle) | f (Fin.cons w.1 w.2) ≠ 0} :=
      (isOpen_ne_fun ((continuous_finiteLaurentEvaluation_circle p).comp hcons)
        continuous_const).measurableSet
    have hprod : ∀ᵐ w ∂meas.prod (Measure.pi fun _ : Fin n => meas), f (Fin.cons w.1 w.2) ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae hs).mpr
      apply (Measure.ae_ae_comm hs).mpr
      filter_upwards [ih (q.coeff q.natDegree) hcoeff] with y hy
      let c : Fin n → ℂˣ := fun i => Circle.toUnits (y i)
      let ψ := (finiteLaurentEvaluation c).toRingHom
      let Q := q.map ψ
      have hQ : Q ≠ 0 := by
        intro hz
        apply hy
        change ψ (q.coeff q.natDegree) = 0
        rw [← Polynomial.coeff_map, show q.map ψ = Q from rfl, hz, Polynomial.coeff_zero]
      have hf : {x : Circle | Q.IsRoot (x : ℂ)}.Finite :=
        (Polynomial.finite_setOfPred_isRoot hQ).preimage Circle.coe_injective.injOn
      have hne : ∀ᵐ (x : Circle) ∂meas, ¬ Q.IsRoot (x : ℂ) :=
        ae_iff.mpr (by simpa using hf.measure_zero meas)
      filter_upwards [hne] with x hx hz
      apply hx
      change Q.eval (x : ℂ) = 0
      have hcoords : (fun i => Circle.toUnits ((Fin.cons x y : Fin (n + 1) → Circle) i)) =
          (Fin.cons (Circle.toUnits x) c : Fin (n + 1) → ℂˣ) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have hz' : finiteLaurentEvaluation (Fin.cons (Circle.toUnits x) c : Fin (n + 1) → ℂˣ) p = 0 := by
        unfold f at hz
        rwa [hcoords] at hz
      change (q.map ψ).eval ((Circle.toUnits x : ℂˣ) : ℂ) = 0
      rw [Polynomial.eval_map, ← LaurentPolynomial.eval₂_toLaurent, hq, map_mul]
      change LaurentPolynomial.eval₂ ψ (Circle.toUnits x) (finiteLaurentSuccessorEquiv ℂ n p) * _ = 0
      rw [← finiteLaurentEvaluation_cons, hz', zero_mul]
    have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => meas) 0
    have h' := (ae_map_iff h.measurable.aemeasurable hs).mp (h.map_eq.symm ▸ hprod)
    simpa [f, MeasurableEquiv.piFinSuccAbove, Fin.cons_self_tail] using h'

section Actual

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance : TopologicalSpace (GroupScheme.rationalPoints G) :=
  rationalPointTopology F G.X

/-- Nonvanishing of a nonzero regular function is conull for every Haar
normalization on the actual unitary unramified character group. -/
theorem ae_rationalUnitaryRegularRestriction_ne_zero
    (hG : GroupScheme.IsConnectedReductive G)
    (meas : Measure (unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters G ψ).toMul)))
    [meas.IsHaarMeasure]
    (b : unramifiedRegularFunctions (fun ψ => (rationalNormCharacters G ψ).toMul))
    (hb : b ≠ 0) :
    ∀ᵐ χ ∂meas, rationalUnitaryRegularRestriction G b χ ≠ 0 := by
  let e := rationalCanonicalUnitaryUnramifiedCharacterCoordinates G hG
  let a := rationalCanonicalUnramifiedLaurentAlgebraEquiv G hG
  have : Nontrivial Circle := ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩
  let circleHaar : Measure Circle := Measure.haarMeasure ⊤
  let ν := Measure.pi (fun _ : Fin (rationalImageRank G) => circleHaar)
  have : ν.IsHaarMeasure := by unfold ν circleHaar; infer_instance
  have : (meas.map e).IsHaarMeasure := e.isHaarMeasure_map meas
  have : IsFiniteMeasure (meas.map e) := by
    constructor
    exact isCompact_univ.measure_lt_top
  have hac : meas.map e ≪ ν := Measure.absolutelyContinuous_isHaarMeasure _ _
  have hp : a.symm b ≠ 0 := by
    intro h
    exact hb (a.symm.injective (h.trans (map_zero a.symm).symm))
  have h := (ae_finiteLaurentEvaluation_circle_ne_zero circleHaar (a.symm b) hp).filter_mono
    (Measure.ae_mono' hac)
  filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable h] with z hz
  have hEval := rationalUnramifiedLaurentAlgebraEquiv_eval_unitary G hG (a.symm b) (e z)
  change rationalUnitaryRegularRestriction G (a (a.symm b)) (e.symm (e z)) = _ at hEval
  rw [a.apply_symm_apply, e.symm_apply_apply] at hEval
  exact fun hzero => hz (hEval.symm.trans hzero)

open UnramifiedOperatorFamily

set_option hygiene false in
local notation "ν" => fun ψ => (rationalNormCharacters G ψ).toMul

/-- Every chosen continuation over a nonempty region is regular at almost
every unitary parameter for the actual character-group Haar measure. -/
theorem ae_continuation_regularRegion
    (hG : GroupScheme.IsConnectedReductive G)
    (meas : Measure (unitaryUnramifiedCharacters ν)) [meas.IsHaarMeasure]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {Ω : Set (unramifiedCharacters ν)} {A : Ω → V →ₗ[ℂ] W}
    (p : RationalOperatorContinuationData Ω A) (hΩ : Ω.Nonempty) :
    ∀ᵐ z ∂meas, (⟨z.val, z.property.1⟩ : unramifiedCharacters ν) ∈ p.regularRegion :=
  ae_rationalUnitaryRegularRestriction_ne_zero G hG meas p.denominator (p.denominator_ne_zero hΩ)

/-- On the unitary group the regular region tested at the inverse parameter
is also conull. -/
theorem ae_continuation_regularRegion_inv
    (hG : GroupScheme.IsConnectedReductive G)
    (meas : Measure (unitaryUnramifiedCharacters ν)) [meas.IsHaarMeasure]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {Ω : Set (unramifiedCharacters ν)} {A : Ω → V →ₗ[ℂ] W}
    (p : RationalOperatorContinuationData Ω A) (hΩ : Ω.Nonempty) :
    ∀ᵐ z ∂meas, (⟨z.val, z.property.1⟩ : unramifiedCharacters ν)⁻¹ ∈ p.regularRegion := by
  have h : (Inv.inv ⁻¹' Ω).Nonempty := by
    obtain ⟨z, hz⟩ := hΩ
    exact ⟨z⁻¹, by simpa only [Set.mem_preimage, inv_inv] using hz⟩
  exact ae_continuation_regularRegion G hG meas p.inversion h

end Actual

end Langlands.Plancherel
