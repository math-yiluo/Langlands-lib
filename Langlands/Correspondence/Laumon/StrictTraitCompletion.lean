import Langlands.Correspondence.Laumon.NearbyGenericFibre
import Langlands.Correspondence.Laumon.NearbyGenericFibreLift
import Langlands.Correspondence.Laumon.StrictTargetTraitStrictlyHenselian
import Langlands.Correspondence.Laumon.EndRingDvr
import WeilConjectures.TraceFormula.Specialization.TraitChangeInvariance

/-!
# The strict target trait in the power series over its constants

For a finite field `k`, let `κ = endConstants k`, an algebraically closed field. This module
embeds the ring `R^nr = endStrictRing k` of the strict target trait into the power series ring
`κ⟦t⟧`, sending the uniformizer to `t`. Classically such a map is the completion
`R^nr ⟶ k̄⟦t⟧` of the strict henselization; here it is built inside the field
`Ω₂ = traitGenericField κ` of the geometric generic point of `Spec κ⟦t⟧`, and the module proves
only the properties listed below. As `ι'` is injective and local, the induced map of spectra is a
surjective morphism of strictly local traits as in SGA 4½, *Th. finitude*, Proposition 3.7. The
equality of maximal ideals is not a hypothesis there; it is an additional hypothesis of the
finite-coefficient exchange theorem `isIso_pullbackExchange_app_of_isPullback_trait_finite` of
weil-conjectures.

## Main results

- `genericCompletionHom`: an embedding `Ω_s ⟶ Ω₂` of the separable generic closure
  `Ω_s = endGenericClosure k`, which on the end ring `endRing k ⊆ k⟦t⟧` is
  `k⟦t⟧ ⟶ κ⟦t⟧ ⟶ Ω₂` (`genericCompletionHom_endRing`).
- `constantsCompletionMap`: the automorphism `σ` of `κ` such that `Ω_s ⟶ Ω₂` sends a constant
  `c` to the constant `σ c`; `constantsCompletionMap_bijective`.
- `strictTraitCompletion`: the homomorphism `ι' : R^nr ⟶ κ⟦t⟧` through which `R^nr ⟶ Ω_s ⟶ Ω₂`
  factors. It is injective (`strictTraitCompletion_injective`), local
  (`isLocalHom_strictTraitCompletion`), sends the uniformizer to `X`
  (`strictTraitCompletion_strictUniformizer`) and the maximal ideal of `R^nr` generates that of
  `κ⟦t⟧` (`maximalIdeal_powerSeries_eq_map_strictTraitCompletion`).
- `strictTraitResidueEquiv`: the reduction of `ι'` modulo `t` is a ring isomorphism from the
  residue ring `R^nr/(t)` onto `κ`; `constantCoeff_strictTraitCompletion_comp_iso`.
- `algebraicCompletionHom`: an extension `Ω_a ⟶ Ω₂` of `Ω_s ⟶ Ω₂` to the algebraic closure
  `Ω_a = algebraicGenericClosure k`, with the square `algebraicCompletionHom_comp_strict`.
-/

noncomputable section

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section General

/-- An element of a field that is integral over an algebraically closed subfield, given by a ring
homomorphism `e`, lies in the image of `e`. -/
theorem mem_range_of_isIntegralElem_of_isAlgClosed {E Ω : Type*} [Field E] [IsAlgClosed E]
    [Field Ω] (e : E →+* Ω) {x : Ω} (hx : e.IsIntegralElem x) : x ∈ e.range := by
  let := e.toAlgebra
  have hx' : IsIntegral E x := hx
  have h := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hx')
  have hq : (minpoly E x).leadingCoeff = 1 := minpoly.monic hx'
  have h0 : Polynomial.aeval x (minpoly E x) = 0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul,
    Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
    add_eq_zero_iff_eq_neg] at h0
  exact ⟨-(minpoly E x).coeff 0, by rw [map_neg]; exact h0.symm⟩

/-- A ring homomorphism `f` whose image lies in the image of an injective ring homomorphism `e`,
as a ring homomorphism to the source of `e`. -/
def ringHomFactor {A B C : Type*} [Ring A] [Ring B] [Ring C] (e : A →+* B)
    (he : Function.Injective e) (f : C →+* B) (hf : ∀ c, f c ∈ e.range) : C →+* A :=
  (RingEquiv.ofBijective e.rangeRestrict
      ⟨fun _ _ h => he (congrArg Subtype.val h), e.rangeRestrict_surjective⟩).symm.toRingHom.comp
    (f.codRestrict e.range hf)

theorem comp_ringHomFactor {A B C : Type*} [Ring A] [Ring B] [Ring C] (e : A →+* B)
    (he : Function.Injective e) (f : C →+* B) (hf : ∀ c, f c ∈ e.range) :
    e.comp (ringHomFactor e he f hf) = f := by
  ext c
  set r := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => he (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  have h : r (r.symm (f.codRestrict e.range hf c)) = f.codRestrict e.range hf c :=
    r.apply_symm_apply _
  exact congrArg Subtype.val h

theorem ringHomFactor_apply {A B C : Type*} [Ring A] [Ring B] [Ring C] (e : A →+* B)
    (he : Function.Injective e) (f : C →+* B) (hf : ∀ c, f c ∈ e.range) (c : C) :
    e (ringHomFactor e he f hf c) = f c :=
  RingHom.congr_fun (comp_ringHomFactor e he f hf) c

end General

variable (k : Type u) [Field k]

section Completion

/-- The power series over `k` as power series over the constants `κ = endConstants k`. -/
def constantsPowerSeriesMap : PowerSeries k →+* PowerSeries (endConstants k) :=
  PowerSeries.map (endConstantsHom k)

theorem constantsPowerSeriesMap_injective : Function.Injective (constantsPowerSeriesMap k) :=
  PowerSeries.map_injective _ (endConstantsHom k).injective

/-- The Laurent series over `k` in `Ω₂`, through the power series over the constants. -/
def laurentCompletionHom : LaurentSeries k →+* traitGenericField (endConstants k) :=
  IsFractionRing.lift (A := PowerSeries k) (K := LaurentSeries k)
    (g := (algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))).comp
      (constantsPowerSeriesMap k))
    ((algebraMap_traitGenericField_injective _).comp (constantsPowerSeriesMap_injective k))

theorem laurentCompletionHom_ofPowerSeries (p : PowerSeries k) :
    laurentCompletionHom k (HahnSeries.ofPowerSeries ℤ k p) =
      algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))
        (constantsPowerSeriesMap k p) := by
  rw [← LaurentSeries.coe_algebraMap]
  exact IsFractionRing.lift_algebraMap _ p

/-- An embedding of the separable closure of `k((t))` in `Ω₂` over `k((t))`. -/
def sepClosureCompletionHom :
    SeparableClosure (LaurentSeries k) →+* traitGenericField (endConstants k) :=
  letI := (laurentCompletionHom k).toAlgebra
  (IsSepClosed.lift (K := LaurentSeries k) (L := SeparableClosure (LaurentSeries k))
    (M := traitGenericField (endConstants k))).toRingHom

theorem sepClosureCompletionHom_algebraMap (x : LaurentSeries k) :
    sepClosureCompletionHom k (algebraMap (LaurentSeries k) _ x) = laurentCompletionHom k x := by
  let := (laurentCompletionHom k).toAlgebra
  exact (IsSepClosed.lift (K := LaurentSeries k) (L := SeparableClosure (LaurentSeries k))
    (M := traitGenericField (endConstants k))).commutes x

/-- The separable generic closure `Ω_s` in `Ω₂`. -/
def genericCompletionHom : endGenericClosure k →+* traitGenericField (endConstants k) :=
  (sepClosureCompletionHom k).comp (endGenericClosure k).val.toRingHom

/-- The constants `κ ⟶ κ⟦t⟧ ⟶ Ω₂`. -/
def constantsCompletionHom : endConstants k →+* traitGenericField (endConstants k) :=
  (algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))).comp
    (PowerSeries.C (R := endConstants k))

theorem genericCompletionHom_endRing (r : endRing k) :
    genericCompletionHom k (algebraMap (endField k) (endGenericClosure k)
      ((endRing k).subtype r)) =
      algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))
        (constantsPowerSeriesMap k (endPowerSeriesHom k r)) := by
  rw [← laurentCompletionHom_ofPowerSeries, ofPowerSeries_endPowerSeriesHom,
    ← sepClosureCompletionHom_algebraMap]
  rfl

theorem genericCompletionHom_comp_constants :
    letI := endClosureConstantAlgebra k
    (genericCompletionHom k).comp (algebraMap k (endGenericClosure k)) =
      (constantsCompletionHom k).comp (endConstantsHom k) := by
  let := endClosureConstantAlgebra k
  ext a
  change genericCompletionHom k (algebraMap (endField k) (endGenericClosure k)
    ((endRing k).subtype (endConstantHom k a))) = _
  rw [genericCompletionHom_endRing]
  simp [constantsCompletionHom, constantsPowerSeriesMap, endPowerSeriesHom_endConstantHom]

end Completion

section Embedding

variable [Finite k]

/-- The image in `Ω₂` of a constant of `Ω_s` is the image of a constant of `κ`: it is integral over
the image of `k`, and `κ` is algebraically closed. -/
theorem genericCompletionHom_constant_mem_range (c : endConstants k) :
    genericCompletionHom k (c : endGenericClosure k) ∈ (constantsCompletionHom k).range := by
  have := isAlgClosed_endConstants k
  refine mem_range_of_isIntegralElem_of_isAlgClosed _ ?_
  let := endClosureConstantAlgebra k
  have hint : IsIntegral k (c : endGenericClosure k) := c.property
  obtain ⟨p, hp, hpc⟩ := hint
  refine ⟨p.map (endConstantsHom k), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← genericCompletionHom_comp_constants, ← Polynomial.hom_eval₂, hpc,
    map_zero]

omit [Finite k] in
theorem constantsCompletionHom_injective : Function.Injective (constantsCompletionHom k) :=
  (constantsCompletionHom k).injective

/-- The endomorphism `σ` of the constants `κ` induced by the embedding of `Ω_s` in `Ω₂`:
`Ω_s ⟶ Ω₂` sends a constant `c` to the constant `σ c` of `κ⟦t⟧`. -/
def constantsCompletionMap : endConstants k →+* endConstants k :=
  ringHomFactor (constantsCompletionHom k) (constantsCompletionHom_injective k)
    ((genericCompletionHom k).comp (endConstants k).subtype)
    (genericCompletionHom_constant_mem_range k)

theorem constantsCompletionHom_constantsCompletionMap (c : endConstants k) :
    constantsCompletionHom k (constantsCompletionMap k c) =
      genericCompletionHom k (c : endGenericClosure k) :=
  ringHomFactor_apply _ _ _ _ c

/-- `σ` fixes the image of `k`. -/
theorem constantsCompletionMap_endConstantsHom (a : k) :
    constantsCompletionMap k (endConstantsHom k a) = endConstantsHom k a := by
  apply constantsCompletionHom_injective k
  rw [constantsCompletionHom_constantsCompletionMap]
  let := endClosureConstantAlgebra k
  exact RingHom.congr_fun (genericCompletionHom_comp_constants k) a

omit [Finite k] in
/-- The constants are integral over `k`. -/
theorem isIntegral_endConstants (c : endConstants k) :
    letI := (endConstantsHom k).toAlgebra
    IsIntegral k c := by
  let := (endConstantsHom k).toAlgebra
  let := endClosureConstantAlgebra k
  have hint : IsIntegral k (c : endGenericClosure k) := c.property
  obtain ⟨p, hp, hpc⟩ := hint
  refine ⟨p, hp, Subtype.val_injective ?_⟩
  change (endConstants k).subtype (Polynomial.eval₂ (endConstantsHom k) c p) = 0
  rw [Polynomial.hom_eval₂]
  exact hpc

/-- `σ` is an automorphism: an endomorphism of the algebraic extension `κ` of `k` over `k`. -/
theorem constantsCompletionMap_bijective : Function.Bijective (constantsCompletionMap k) := by
  let : Algebra k (endConstants k) := (endConstantsHom k).toAlgebra
  have : Algebra.IsAlgebraic k (endConstants k) :=
    ⟨fun c => (isIntegral_endConstants k c).isAlgebraic⟩
  let σ : endConstants k →ₐ[k] endConstants k :=
    { constantsCompletionMap k with commutes' := constantsCompletionMap_endConstantsHom k }
  exact Algebra.IsAlgebraic.algHom_bijective σ

/-- The embedding `R^nr ⟶ Ω_s ⟶ Ω₂`. -/
def strictCompletionHom : endStrictRing k →+* traitGenericField (endConstants k) :=
  (genericCompletionHom k).comp (strictGenericHom k)

/-- The image of `R^nr` in `Ω₂` lies in `κ⟦t⟧`: `R^nr` is generated by the end ring and the
constants (`endStrictRing_eq_closure`). -/
theorem strictCompletionHom_mem_range (x : endStrictRing k) :
    strictCompletionHom k x ∈
      (algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))).range := by
  let S : Subring (endUnramifiedField k) :=
    (algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))).range.comap
      ((genericCompletionHom k).comp (endUnramifiedField k).toSubfield.subtype)
  have hle : Subring.closure
      (Set.range ((endUnramifiedInclusion k).comp (endRing k).subtype) ∪
        {x : endUnramifiedField k | (x : endGenericClosure k) ∈ endConstants k}) ≤ S := by
    rw [Subring.closure_le]
    rintro y (⟨r, rfl⟩ | hy)
    · exact ⟨constantsPowerSeriesMap k (endPowerSeriesHom k r),
        (genericCompletionHom_endRing k r).symm⟩
    · obtain ⟨z, hz⟩ := genericCompletionHom_constant_mem_range k ⟨_, hy⟩
      exact ⟨PowerSeries.C z, hz⟩
  exact hle (mem_closure k x)

/-- **The strict trait in the power series over its constants**: the injective local
homomorphism `ι' : R^nr ⟶ κ⟦t⟧` through which `R^nr ⟶ Ω_s ⟶ Ω₂` factors. -/
def strictTraitCompletion : endStrictRing k →+* PowerSeries (endConstants k) :=
  ringHomFactor _ (algebraMap_traitGenericField_injective _) (strictCompletionHom k)
    (strictCompletionHom_mem_range k)

theorem algebraMap_strictTraitCompletion (x : endStrictRing k) :
    algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))
      (strictTraitCompletion k x) = strictCompletionHom k x :=
  ringHomFactor_apply _ _ _ _ x

theorem algebraMap_comp_strictTraitCompletion :
    (algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))).comp
      (strictTraitCompletion k) = strictCompletionHom k :=
  comp_ringHomFactor _ _ _ _

theorem strictTraitCompletion_injective : Function.Injective (strictTraitCompletion k) := by
  intro x y h
  have h' := congrArg
    (algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))) h
  rw [algebraMap_strictTraitCompletion, algebraMap_strictTraitCompletion] at h'
  have h'' : genericCompletionHom k (strictGenericHom k x) =
      genericCompletionHom k (strictGenericHom k y) := h'
  exact Subtype.val_injective (Subtype.val_injective ((genericCompletionHom k).injective h''))

theorem strictTraitCompletion_endStrictRingHom (r : endRing k) :
    strictTraitCompletion k (endStrictRingHom k r) =
      constantsPowerSeriesMap k (endPowerSeriesHom k r) := by
  apply algebraMap_traitGenericField_injective
  rw [algebraMap_strictTraitCompletion]
  exact genericCompletionHom_endRing k r

theorem strictTraitCompletion_strictUniformizer :
    strictTraitCompletion k (strictUniformizer k) = PowerSeries.X := by
  rw [strictUniformizer, strictTraitCompletion_endStrictRingHom, endPowerSeriesHom_endUniformizer,
    constantsPowerSeriesMap, PowerSeries.map_X]

theorem strictTraitCompletion_strictConstantsHom (c : endConstants k) :
    strictTraitCompletion k (strictConstantsHom k c) =
      PowerSeries.C (constantsCompletionMap k c) := by
  apply algebraMap_traitGenericField_injective
  rw [algebraMap_strictTraitCompletion]
  exact (constantsCompletionHom_constantsCompletionMap k c).symm

/-- `ι'` sends `y * t` to `ι' y * X`. -/
theorem strictTraitCompletion_mul_strictUniformizer (y : endStrictRing k) :
    strictTraitCompletion k (y * strictUniformizer k) =
      strictTraitCompletion k y * PowerSeries.X :=
  ((strictTraitCompletion k).map_mul y (strictUniformizer k)).trans
    (congrArg (strictTraitCompletion k y * ·) (strictTraitCompletion_strictUniformizer k))

/-- `ι'` sends the ideal `(t)` to power series with vanishing constant coefficient. -/
theorem constantCoeff_strictTraitCompletion_of_mem {x : endStrictRing k}
    (hx : x ∈ strictMaximalIdeal k) :
    PowerSeries.constantCoeff (strictTraitCompletion k x) = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [strictTraitCompletion_mul_strictUniformizer, map_mul, PowerSeries.constantCoeff_X, mul_zero]

/-- `ι'` is a local homomorphism: a non-unit of `R^nr` is a multiple of `t`. -/
instance isLocalHom_strictTraitCompletion : IsLocalHom (strictTraitCompletion k) where
  map_nonunit x hx := by
    by_contra h
    have hm : x ∈ strictMaximalIdeal k := by
      rw [← maximalIdeal_endStrictRing]
      exact (mem_maximalIdeal x).mpr h
    have h0 := constantCoeff_strictTraitCompletion_of_mem k hm
    rw [PowerSeries.isUnit_iff_constantCoeff, h0] at hx
    exact not_isUnit_zero hx

/-- `ι'` is unramified: the maximal ideal `(t)` of `κ⟦t⟧` is generated by that of `R^nr`. -/
theorem maximalIdeal_powerSeries_eq_map_strictTraitCompletion :
    maximalIdeal (PowerSeries (endConstants k)) =
      (maximalIdeal (endStrictRing k)).map (strictTraitCompletion k) := by
  rw [maximalIdeal_endStrictRing, strictMaximalIdeal, Ideal.map_span, Set.image_singleton,
    strictTraitCompletion_strictUniformizer, PowerSeries.maximalIdeal_eq_span_X]

/-- The reduction of `ι'`, from the residue ring `k̄ = R^nr/(t)` to `κ`. -/
def strictTraitResidueHom : strictResidueRing k →+* endConstants k :=
  Ideal.Quotient.lift (strictMaximalIdeal k)
    ((PowerSeries.constantCoeff (R := endConstants k)).comp (strictTraitCompletion k))
    (fun a ha => (RingHom.comp_apply _ _ a).trans (constantCoeff_strictTraitCompletion_of_mem k ha))

theorem strictTraitResidueHom_strictResidue (x : endStrictRing k) :
    strictTraitResidueHom k (strictResidue k x) =
      PowerSeries.constantCoeff (strictTraitCompletion k x) :=
  (Ideal.Quotient.lift_mk _ _ _).trans (RingHom.comp_apply _ _ x)

theorem strictTraitResidueHom_strictConstantsResidue (c : endConstants k) :
    strictTraitResidueHom k (strictConstantsResidue k c) = constantsCompletionMap k c := by
  have h : strictConstantsResidue k c = strictResidue k (strictConstantsHom k c) := rfl
  rw [h, strictTraitResidueHom_strictResidue, strictTraitCompletion_strictConstantsHom,
    PowerSeries.constantCoeff_C]

theorem strictTraitResidueHom_bijective : Function.Bijective (strictTraitResidueHom k) := by
  have hc := strictConstantsResidue_bijective k
  have hσ := constantsCompletionMap_bijective k
  have h := strictTraitResidueHom_strictConstantsResidue k
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · obtain ⟨a', rfl⟩ := hc.2 a
    obtain ⟨b', rfl⟩ := hc.2 b
    rw [h, h] at hab
    rw [hσ.1 hab]
  · obtain ⟨c, rfl⟩ := hσ.2 z
    exact ⟨_, h c⟩

/-- The residue field `k̄` of `R^nr` identified with `κ` through `ι'`. -/
def strictTraitResidueEquiv : strictResidueRing k ≃+* endConstants k :=
  RingEquiv.ofBijective (strictTraitResidueHom k) (strictTraitResidueHom_bijective k)

/-- `ι'` reduces to `strictTraitResidueEquiv` modulo `t`. -/
theorem strictTraitResidueEquiv_comp_strictResidue :
    (strictTraitResidueEquiv k).toRingHom.comp (strictResidue k) =
      (PowerSeries.constantCoeff (R := endConstants k)).comp (strictTraitCompletion k) :=
  RingHom.ext fun x => strictTraitResidueHom_strictResidue k x

/-- The inverse of `strictTraitResidueEquiv` recovers the residue map from `ι'`. -/
theorem strictTraitResidueEquiv_symm_constantCoeff (x : endStrictRing k) :
    (strictTraitResidueEquiv k).symm (PowerSeries.constantCoeff (strictTraitCompletion k x)) =
      strictResidue k x := by
  have h : strictTraitResidueEquiv k (strictResidue k x) =
      PowerSeries.constantCoeff (strictTraitCompletion k x) :=
    strictTraitResidueHom_strictResidue k x
  rw [← h, RingEquiv.symm_apply_apply]

/-- The residue map of `R^nr` is the reduction of `ι'` followed by `κ ≅ k̄`. -/
theorem constantCoeff_strictTraitCompletion_comp_iso :
    CommRingCat.ofHom ((PowerSeries.constantCoeff (R := endConstants k)).comp
        (strictTraitCompletion k)) ≫ (strictTraitResidueEquiv k).symm.toCommRingCatIso.hom =
      CommRingCat.ofHom (strictResidue k) := by
  ext x
  exact strictTraitResidueEquiv_symm_constantCoeff k x

/-- An extension `Ω_a ⟶ Ω₂` of `Ω_s ⟶ Ω₂` to the algebraic closure `Ω_a` of `Ω_s`. -/
def algebraicCompletionHom :
    algebraicGenericClosure k →+* traitGenericField (endConstants k) :=
  letI := (genericCompletionHom k).toAlgebra
  haveI : Algebra.IsAlgebraic (endGenericClosure k) (algebraicGenericClosure k) :=
    (isAlgClosure_algebraicGenericClosure k).isAlgebraic
  haveI : @Module.IsTorsionFree (endGenericClosure k) (traitGenericField (endConstants k)) _ _
      (genericCompletionHom k).toAlgebra.toModule :=
    @DivisionSemiring.to_moduleIsTorsionFree _ _ _ _ (genericCompletionHom k).toAlgebra.toModule
  (IsAlgClosed.lift (R := endGenericClosure k) (S := algebraicGenericClosure k)
    (M := traitGenericField (endConstants k))).toRingHom

omit [Finite k] in
theorem algebraicCompletionHom_comp_algebraMap :
    (algebraicCompletionHom k).comp
        (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      genericCompletionHom k := by
  let := (genericCompletionHom k).toAlgebra
  have : Algebra.IsAlgebraic (endGenericClosure k) (algebraicGenericClosure k) :=
    (isAlgClosure_algebraicGenericClosure k).isAlgebraic
  have : @Module.IsTorsionFree (endGenericClosure k) (traitGenericField (endConstants k)) _ _
      (genericCompletionHom k).toAlgebra.toModule :=
    @DivisionSemiring.to_moduleIsTorsionFree _ _ _ _ (genericCompletionHom k).toAlgebra.toModule
  exact RingHom.ext fun x => (IsAlgClosed.lift (R := endGenericClosure k)
    (S := algebraicGenericClosure k) (M := traitGenericField (endConstants k))).commutes x

/-- The square `R^nr ⟶ Ω_a ⟶ Ω₂ = R^nr ⟶ κ⟦t⟧ ⟶ Ω₂` of the change of trait. -/
theorem algebraicCompletionHom_comp_strict :
    (algebraicCompletionHom k).comp
        ((algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
          (endStrictRing k).subtype) =
      (algebraMap (PowerSeries (endConstants k)) (traitGenericField (endConstants k))).comp
        (strictTraitCompletion k) := by
  rw [algebraMap_comp_strictTraitCompletion, algebraMap_unramified_algebraicGenericClosure]
  refine RingHom.ext fun x => ?_
  exact RingHom.congr_fun (algebraicCompletionHom_comp_algebraMap k) _

omit [Finite k] in
/-- The residue field of `R^nr` has characteristic `ringChar k`. -/
theorem ringChar_dvd_of_residueField (n : ℕ) (hn : (n : ResidueField (endStrictRing k)) = 0) :
    ringChar k ∣ n := by
  have h : ((residue (endStrictRing k)).comp ((endStrictRingHom k).comp (endConstantHom k)))
      (n : k) = 0 := by
    rw [map_natCast]
    exact hn
  rw [map_eq_zero_iff _ (RingHom.injective _)] at h
  exact ringChar.dvd h

omit [Finite k] in
/-- `κ` has characteristic `ringChar k`. -/
theorem ringChar_dvd_of_endConstants (n : ℕ) (hn : (n : endConstants k) = 0) :
    ringChar k ∣ n := by
  have h : endConstantsHom k (n : k) = 0 := by
    rw [map_natCast]
    exact hn
  rw [map_eq_zero_iff _ (RingHom.injective _)] at h
  exact ringChar.dvd h

end Embedding

end Langlands.Henniart.Laumon
