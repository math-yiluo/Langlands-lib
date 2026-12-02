import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationFiniteBaseChange
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationCanonicalMap
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationClosedFiberComparison
import WeilConjectures.RingTheory.ProEtale.WStrictlyLocalUniversalHomeomorphism
import WeilConjectures.RingTheory.ProEtale.IntegralLocal

/-! # Strict localization along a universal homeomorphism -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

private theorem strictlyHenselian_of_isUniversalHomeomorphism
    {A B : CommRingCat.{u}} [IsStrictlyHenselianLocalRing A]
    (φ : A ⟶ B) [IsUniversalHomeomorphism (Spec.map φ)] :
    IsStrictlyHenselianLocalRing B := by
  have hIntegral : φ.hom.IsIntegral := IsIntegralHom.SpecMap_iff.mp inferInstance
  let : Algebra A B := φ.hom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hIntegral⟩
  have hInjective : Function.Injective (PrimeSpectrum.comap φ.hom) :=
    (Spec.map φ).injective
  obtain ⟨b, hb⟩ := (show Function.Surjective (PrimeSpectrum.comap φ.hom) from
    (Spec.map φ).surjective) (IsLocalRing.closedPoint A)
  have hcomap : b.asIdeal.comap φ.hom = IsLocalRing.maximalIdeal A :=
    congrArg PrimeSpectrum.asIdeal hb
  have hbMax : b.asIdeal.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap φ.hom hIntegral
    rw [hcomap]
    infer_instance
  let : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨b.asIdeal, hbMax, fun m hm ↦ by
    let c : PrimeSpectrum B := ⟨m, hm.isPrime⟩
    have hcMax : (m.comap φ.hom).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) m
    have hc : PrimeSpectrum.comap φ.hom c = IsLocalRing.closedPoint A :=
      PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hcMax)
    exact congrArg PrimeSpectrum.asIdeal (hInjective (hc.trans hb.symm))⟩
  have : IsLocalHom (algebraMap A B) := by
    apply (IsLocalRing.isLocalHom_iff_comap_closedPoint _).2
    have h : IsLocalRing.closedPoint B = b :=
      PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hbMax).symm
    rw [h]
    exact hb
  have : HenselianLocalRing B := HenselianLocalRing.of_isIntegral A B
  have := Algebra.IsAlgebraic.residueField_of_isIntegral (R := A) (S := B)
  exact ⟨Algebra.IsAlgebraic.isSepClosed (F := IsLocalRing.ResidueField A)⟩

/-- The strict localization square along a universal homeomorphism is cartesian. -/
theorem isPullback_strictLocalization_of_isUniversalHomeomorphism
    {Z W : Scheme.{u}} (ρ : Z ⟶ W) [IsUniversalHomeomorphism ρ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    IsPullback (strictLocalizationMap ρ z) (strictLocalizationToBase z)
      (strictLocalizationToBase (z ≫ ρ)) ρ := by
  let s := strictLocalizationToBase (z ≫ ρ)
  let P := pullback s ρ
  let a := strictLocalizationToPullback ρ z
  let j := pullback.fst s ρ
  have : IsAffine P := isAffine_of_isAffineHom j
  let f := P.isoSpec.inv ≫ j
  let φ : strictHenselization (z ≫ ρ) ⟶ Γ(P, ⊤) := Spec.preimage f
  have hφ : Spec.map φ = f := Spec.map_preimage _
  have : IsUniversalHomeomorphism f := inferInstanceAs
    (IsUniversalHomeomorphism (P.isoSpec.inv ≫ pullback.fst s ρ))
  have : IsUniversalHomeomorphism (Spec.map φ) := hφ.symm ▸ ‹IsUniversalHomeomorphism f›
  have := isStrictlyHenselianLocalRing_strictHenselization' (z ≫ ρ)
  have := strictlyHenselian_of_isUniversalHomeomorphism φ
  let p := Spec.map (strictHenselizationEval z) ≫ a ≫ P.isoSpec.hom
  have hp : p ≫ P.isoSpec.inv = Spec.map (strictHenselizationEval z) ≫ a := by
    simp [p]
  have hpf : p ≫ f = Spec.map (strictHenselizationEval (z ≫ ρ)) := by
    dsimp only [f]
    rw [← Category.assoc, hp, Category.assoc, strictLocalizationToPullback_fst,
      spec_map_strictHenselizationEval_comp_strictLocalizationMap]
  have hp₀ : p (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint Γ(P, ⊤) := by
    let x₀ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
    let y₀ : Spec Γ(P, ⊤) := IsLocalRing.closedPoint Γ(P, ⊤)
    apply f.injective
    change (p ≫ f) x₀ = f y₀
    rw [hpf, ← hφ, spec_map_strictHenselizationEval_apply (z ≫ ρ) x₀]
    have hIntegral : φ.hom.IsIntegral := IsIntegralHom.SpecMap_iff.mp inferInstance
    have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal φ.hom hIntegral
      (IsLocalRing.maximalIdeal Γ(P, ⊤))
    exact (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hm)).symm
  obtain ⟨k, hk, hka⟩ :=
    exists_isIso_comp_eq_strictLocalizationToPullback ρ z _ P.isoSpec.inv p hp₀ hp
  have : IsIso (strictLocalizationToPullback ρ z) :=
    hka ▸ IsIso.comp_isIso' hk (inferInstance : IsIso P.isoSpec.inv)
  exact IsPullback.of_iso_pullback ⟨strictLocalizationMap_comp_strictLocalizationToBase ρ z⟩
    (asIso (strictLocalizationToPullback ρ z))
    (strictLocalizationToPullback_fst ρ z) (strictLocalizationToPullback_snd ρ z)

private theorem pointEvaluation_eq_eval
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) :
    CommRingCat.ofHom (strictHenselizationPointEvaluation x) = strictHenselizationEval x := by
  let N := (equivSmallModel.{u} (strictHenselizationNeighbourhoods x)).inverse ⋙
    strictHenselizationAffineInclusion x
  apply (isColimitSmallStrictHenselizationCocone x).hom_ext
  intro j
  change (smallStrictHenselizationCocone x).ι.app j ≫
      (isColimitSmallStrictHenselizationCocone x).desc (strictHenselizationPointCocone x) =
    colimit.ι (strictHenselizationDiagram x) (op (N.obj j.unop)) ≫ strictHenselizationEval x
  rw [(isColimitSmallStrictHenselizationCocone x).fac, strictHenselizationEval, colimit.ι_desc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The small strict-henselization models give the same cartesian square, with the
horizontal morphism characterized by its structural and pointed equations. -/
theorem isPullback_strictHenselization_of_isUniversalHomeomorphism
    {Z W : Scheme.{u}} (ρ : Z ⟶ W) [IsUniversalHomeomorphism ρ]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z)
    (r : strictHenselizationScheme z ⟶ strictHenselizationScheme (z ≫ ρ))
    (hr : r ≫ strictHenselizationStructuralMap (z ≫ ρ) =
      strictHenselizationStructuralMap z ≫ ρ)
    (hp : Spec.map (CommRingCat.ofHom (strictHenselizationRingPointEvaluation z)) ≫ r =
      Spec.map (CommRingCat.ofHom (strictHenselizationRingPointEvaluation (z ≫ ρ)))) :
    IsPullback r (strictHenselizationStructuralMap z)
      (strictHenselizationStructuralMap (z ≫ ρ)) ρ := by
  let e {S : Scheme.{u}} (x : Spec (.of Ω) ⟶ S) :
      strictHenselizationScheme x ≅ strictLocalization x :=
    Scheme.Spec.mapIso (smallStrictHenselizationColimitIso x).symm.op
  let ev {S : Scheme.{u}} (x : Spec (.of Ω) ⟶ S) :
      Spec (.of Ω) ⟶ strictHenselizationScheme x :=
    Spec.map (CommRingCat.ofHom (strictHenselizationRingPointEvaluation x))
  have hbase {S : Scheme.{u}} (x : Spec (.of Ω) ⟶ S) :
      (e x).hom ≫ strictLocalizationToBase x = strictHenselizationStructuralMap x :=
    smallStrictHenselizationColimitIso_toBase x
  have heval {S : Scheme.{u}} (x : Spec (.of Ω) ⟶ S) :
      ev x = Spec.map (strictHenselizationEval x) ≫ (e x).inv :=
    (Spec_map_strictHenselizationRingPointEvaluation x).trans
      (congrArg (fun m ↦ Spec.map m ≫ (e x).inv) (pointEvaluation_eq_eval x))
  have hpoint {S : Scheme.{u}} (x : Spec (.of Ω) ⟶ S) :
      ev x ≫ (e x).hom = Spec.map (strictHenselizationEval x) := by
    rw [heval, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hEq : r = (e z).hom ≫ strictLocalizationMap ρ z ≫ (e (z ≫ ρ)).inv := by
    apply (strictHenselizationMap_existsUnique ρ z).unique ⟨hr, hp⟩
    constructor
    · rw [Category.assoc, Category.assoc, ← hbase (z ≫ ρ), Iso.inv_hom_id_assoc,
        strictLocalizationMap_comp_strictLocalizationToBase, ← Category.assoc, hbase z]
    · change ev z ≫ (e z).hom ≫ strictLocalizationMap ρ z ≫ (e (z ≫ ρ)).inv = ev (z ≫ ρ)
      rw [reassoc_of% (hpoint z),
        reassoc_of% (spec_map_strictHenselizationEval_comp_strictLocalizationMap ρ z),
        ← heval (z ≫ ρ)]
  refine (isPullback_strictLocalization_of_isUniversalHomeomorphism ρ z).of_iso'
    (e z) (e (z ≫ ρ)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
  · rw [hEq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · simpa only [Iso.refl_hom, Category.comp_id] using hbase z
  · simpa only [Iso.refl_hom, Category.comp_id] using hbase (z ≫ ρ)

end AlgebraicGeometry.Scheme
