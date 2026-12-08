import Langlands.AlgebraicGeometry.ConstructibleGenerizations
import Langlands.AlgebraicGeometry.FiniteTypeDomainDimension
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import Langlands.AnthropicFLT.Theorems.Thm_Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
import Langlands.Global.CurvePlaceCompletionLocalField
import Langlands.Global.FunctionFieldValuationPlaces
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # Local-field arcs centered on closed points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Topology
open scoped ValuativeRel

namespace Langlands.AlgebraicGeometry

open NoetherianValuativeCriterion Langlands.Global
open P2MW.S_AlgebraicGeometry_exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one.P2mNormOpen
  (exists_transcendental_finiteDimensional)

/-- The fraction field of a finite-type domain of dimension one admits a rational-function
presentation compatible with the original constant field. -/
theorem exists_functionField_fractionRing_of_ringKrullDim_eq_one
    (E A : Type*) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Algebra.FiniteType E A]
    (hdim : ringKrullDim A = 1) :
    ∃ (presentation : Algebra (RatFunc E) (FractionRing A)),
      letI := presentation
      IsScalarTower E (RatFunc E) (FractionRing A) ∧ FunctionField E (FractionRing A) := by
  obtain ⟨t, ht, hfinite⟩ := exists_transcendental_finiteDimensional E A hdim
  let K := FractionRing A
  let Eₜ := IntermediateField.adjoin E ({t} : Set K)
  let parameterEquiv : RatFunc E ≃ₐ[E] Eₜ := RatFunc.algEquivOfTranscendental t ht
  let : Algebra (RatFunc E) Eₜ := parameterEquiv.toRingHom.toAlgebra
  let : Algebra (RatFunc E) K := Algebra.compHom K (algebraMap (RatFunc E) Eₜ)
  have : IsScalarTower (RatFunc E) Eₜ K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E (RatFunc E) Eₜ :=
    IsScalarTower.of_algebraMap_eq' parameterEquiv.toAlgHom.comp_algebraMap.symm
  have : Module.Finite (RatFunc E) Eₜ :=
    RingHom.finite_algebraMap.mp (RingHom.Finite.of_surjective _ parameterEquiv.surjective)
  have : Module.Finite Eₜ K := hfinite
  exact ⟨inferInstance, IsScalarTower.to₁₂₄ E (RatFunc E) Eₜ K, Module.Finite.trans Eₜ K⟩

/-- A nonempty fibre over a field-valued point admits a generic lift over a finite extension
of that field. -/
private theorem exists_finite_lift_of_nonempty_fibre {B : Type u} [CommRing B]
    {K : Type u} [Field K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of B))
    [LocallyOfFiniteType g] (i : B →+* K)
    (h : (Spec.map (CommRingCat.ofHom i)).base (closedPoint K) ∈ Set.range g.base) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (x : Spec (CommRingCat.of L) ⟶ X),
      x ≫ g = Spec.map (CommRingCat.ofHom ((algebraMap K L).comp i)) := by
  let f := Spec.map (CommRingCat.ofHom i)
  let Y := pullback g f
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (pullback.snd g f)
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', _, _⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := g) (g := f) y (closedPoint K) hy
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Z := Set.univ)
    ⟨y', Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  let zMap := Y.fromSpecResidueField z
  let zToK := zMap ≫ pullback.snd g f
  let ψ := Spec.preimage zToK
  have hψ : Spec.map ψ = zToK := Spec.map_preimage _
  have : IsClosedImmersion zMap :=
    isClosed_singleton_iff_isClosedImmersion.mp (mem_closedPoints_iff.mp hz)
  have hfin : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hψ]
    exact (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr inferInstance
  let L : Type u := Y.residueField z
  let : Algebra K L := ψ.hom.toAlgebra
  have : Module.Finite K L := hfin
  refine ⟨L, inferInstance, inferInstance, inferInstance, zMap ≫ pullback.fst g f, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change zToK ≫ f = _
  rw [← hψ, ← Spec.map_comp]
  rfl

/-- A closed point outside the image of a quasi-compact finite-type morphism over a finite
field, but in the closure of that image, is the center of an integral arc whose generic point
lifts to the source. The fraction field of the arc is a nonarchimedean local field. -/
theorem exists_localFieldArc_of_mem_closure_range
    (E : Type u) [Field E] [Finite E] {C : Type u} [CommRing C] [Algebra E C]
    [Algebra.FiniteType E C] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of C))
    [LocallyOfFiniteType g] [QuasiCompact g] (t : PrimeSpectrum C) [t.asIdeal.IsMaximal]
    (ht : t ∈ closure (Set.range g.base)) (ht' : t ∉ Set.range g.base) :
    ∃ (F : Type u) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
      (_ : IsNonarchimedeanLocalField F) (φ : C →+* 𝒪[F]) (x : Spec (CommRingCat.of F) ⟶ X),
      (maximalIdeal 𝒪[F]).comap φ = t.asIdeal ∧
        x ≫ g = Spec.map (CommRingCat.ofHom ((algebraMap 𝒪[F] F).comp φ)) := by
  classical
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing E C
  have : LocallyOfFinitePresentation g := locallyOfFinitePresentation_of_isNoetherianRing g
  have hconstructible : IsConstructible (Set.range g.base) := by
    simpa only [Set.image_univ] using g.isConstructible_image IsConstructible.univ
  obtain ⟨p, hp, hpt⟩ := exists_specializes_of_mem_closure_of_isConstructible hconstructible ht
  obtain ⟨U, hU, hpU, hUrange⟩ := exists_isOpen_inter_closure_subset hconstructible p hp
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hsU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpU hU
  have : p.asIdeal.IsPrime := p.isPrime
  have hpne : p.asIdeal ≠ t.asIdeal := fun heq => ht' (PrimeSpectrum.ext heq ▸ hp)
  obtain ⟨q, hq, hpq, hqt, hqne, hsq, hcover⟩ :=
    exists_coheightOne p.asIdeal t.asIdeal ((PrimeSpectrum.le_iff_specializes _ _).mpr hpt)
      hpne s hps
  let qPoint : PrimeSpectrum C := ⟨q, hq⟩
  have hqrange : qPoint ∈ Set.range g.base :=
    hUrange ⟨hsU hsq, (PrimeSpectrum.le_iff_mem_closure p qPoint).mp hpq⟩
  let D := C ⧸ q
  let m := mbar q t.asIdeal
  have hm : m.IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hqt)
  have hmHeight := height_mbar q t.asIdeal hqt hqne hcover
  have hdimD : ringKrullDim D = 1 := by
    let : Field (D ⧸ m) := Ideal.Quotient.field m
    rw [← Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType E m,
      hmHeight, ringKrullDim_eq_zero_of_field, add_zero]
    rfl
  let R := Localization.AtPrime m
  let K := FractionRing D
  have hdimR : ringKrullDim R = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m R, hmHeight]
    rfl
  have : IsDomain R :=
    IsLocalization.isDomain_of_le_nonZeroDivisors R (Ideal.primeCompl_le_nonZeroDivisors m)
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing m.primeCompl R inferInstance
  let i : C →+* K := (algebraMap D K).comp (Ideal.Quotient.mk q)
  have hi : RingHom.ker i = q := by
    rw [← RingHom.comap_ker,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective D K),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hqgeneric : (Spec.map (CommRingCat.ofHom i)).base (closedPoint K) = qPoint := by
    apply PrimeSpectrum.ext
    change (maximalIdeal K).comap i = q
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField K), ← RingHom.ker_eq_comap_bot,
      hi]
  obtain ⟨L, _, _, _, x, hx⟩ :=
    exists_finite_lift_of_nonempty_fibre g i (hqgeneric.symm ▸ hqrange)
  obtain ⟨presentation, tower, finite⟩ :=
    exists_functionField_fractionRing_of_ringKrullDim_eq_one E D hdimD
  let : Algebra (RatFunc E) K := presentation
  have : IsScalarTower E (RatFunc E) K := tower
  have : FunctionField E K := finite
  let : Algebra (RatFunc E) L := Algebra.compHom L (algebraMap (RatFunc E) K)
  let : Algebra E L := Algebra.compHom L (algebraMap E K)
  have : IsScalarTower (RatFunc E) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E (RatFunc E) L := IsScalarTower.to₁₂₄ E (RatFunc E) K L
  have : FunctionField E L := Module.Finite.trans K L
  let : Algebra R L := Algebra.compHom L (algebraMap R K)
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨V, hV, hVR, hVmax⟩ := exists_valuationSubring_dominates (K := K) (L := L) hdimR
  have hVproper : V ≠ ⊤ := by
    rintro rfl
    exact IsDiscreteValuationRing.not_isField (⊤ : ValuationSubring L) (Field.toIsField _)
  let v := functionFieldPlaceOfValuationSubring E L V
    (finiteConstants_mem_valuationSubring E L V) hVproper
  let F := curvePlaceCompletion v
  let j : R →+* V := (algebraMap R L).codRestrict V hVR
  let φV : C →+* V := j.comp ((algebraMap D R).comp (Ideal.Quotient.mk q))
  let completionMap : V →+* 𝒪[F] := curvePlaceValuativeIntegersMap v
  have hφV : (algebraMap V L).comp φV = (algebraMap K L).comp i := by
    ext c
    change algebraMap R L (algebraMap D R (Ideal.Quotient.mk q c)) =
      algebraMap K L (algebraMap D K (Ideal.Quotient.mk q c))
    rw [IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply D R K]
  have hjmax : (maximalIdeal V).comap j = maximalIdeal R := by
    ext a
    rw [Ideal.mem_comap, hVmax a, ← ValuationSubring.coe_mem_nonunits_iff]
    rfl
  have hcenter : (maximalIdeal V).comap φV = t.asIdeal := by
    change (maximalIdeal V).comap (j.comp ((algebraMap D R).comp (Ideal.Quotient.mk q))) = _
    rw [← Ideal.comap_comap, hjmax, ← Ideal.comap_comap,
      ← Ideal.under_def, Localization.AtPrime.under_maximalIdeal]
    exact comap_mbar q t.asIdeal hqt
  have hcompletionCenter : (maximalIdeal 𝒪[F]).comap completionMap = maximalIdeal V := by
    ext a
    change curvePlaceValuativeIntegersMap v a ∈ maximalIdeal 𝒪[curvePlaceCompletion v] ↔
      a ∈ maximalIdeal v.toValuationSubring
    rw [← residue_eq_zero_iff]
    erw [← curvePlaceValuativeResidueEquiv_residue v a]
    exact (map_eq_zero_iff _ (curvePlaceValuativeResidueEquiv v).injective).trans
      (residue_eq_zero_iff a)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, completionMap.comp φV,
    Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ x, ?_, ?_⟩
  · rwa [← Ideal.comap_comap, hcompletionCenter]
  · rw [Category.assoc, hx, ← hφV, ← Spec.map_comp]
    rfl

end Langlands.AlgebraicGeometry
