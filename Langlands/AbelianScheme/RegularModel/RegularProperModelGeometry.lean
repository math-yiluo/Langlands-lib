import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MinimalRegularModel
import Langlands.AlgebraicGeometry.AffineStalkModelNeighbourhood
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import Langlands.AlgebraicGeometry.FlatModelDimension
import Langlands.AlgebraicGeometry.GlobalFunctionsFieldProof
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.FibreDimension
import WeilConjectures.AlgebraicGeometry.SteinFactorizationAffine
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth

/-! # Global functions and fibres of a regular proper model -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry in
/-- The valuation ring is the ring of global functions on a regular proper model
of a smooth proper geometrically connected curve. -/
theorem regularProperModel_globalSections_isIso
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i) :
    IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop) := by
  obtain ⟨_, hxproper, hxflat, hi⟩ := hmodel
  obtain ⟨hcsm, hcproper, hcconn⟩ := hc
  let : IsProper x := hxproper
  let : Flat x := hxflat
  let : IsProper c := hcproper
  let : GeometricallyConnected c := hcconn
  let : SmoothOfRelativeDimension 1 c := hcsm
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let f := CommRingCat.ofHom (algebraMap R K)
  let g := Spec.algebraMap R K
  have : IsDominant g :=
    isDominant_specMap_of_injective (algebraMap R K) (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant g := IsSchemeTheoreticallyDominant.of_isDominant g
  have : QuasiCompact g := (quasiCompact_iff_compactSpace g).mpr inferInstance
  have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isPullback hi.flip
  have : QuasiCompact i := MorphismProperty.of_isPullback hi.flip (inferInstance : QuasiCompact g)
  let α := (Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop
  let γ := (Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop
  have : IsIso c.appTop := GlobalFunctionsFieldProof.isIso_appTop_of_field K C c
  have : IsIso γ := inferInstanceAs (IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop))
  let β := i.appTop ≫ inv γ
  have hαi : α ≫ i.appTop = f ≫ γ := by
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop) ≫ i.appTop =
      f ≫ ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop)
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hi.w, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality f, Category.assoc]
  have hcomp : α ≫ β = f := by
    change α ≫ i.appTop ≫ inv γ = f
    rw [← Category.assoc, hαi, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let : Algebra R Γ(X, ⊤) := α.hom.toAlgebra
  let ψ : Γ(X, ⊤) →ₐ[R] K :=
    ⟨β.hom, fun r ↦ congrArg (fun q : CommRingCat.of R ⟶ CommRingCat.of K ↦ q r) hcomp⟩
  have hψ : Function.Injective ψ :=
    ((ConcreteCategory.isIso_iff_bijective (inv γ)).mp inferInstance).injective.comp
      (i.app_injective ⊤)
  have hA : Algebra.IsIntegral R Γ(X, ⊤) :=
    (algebraMap_isIntegral_iff).mp (x.steinFactorization_affine.1)
  change IsIso α
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply IsFractionRing.injective R K
    exact (ψ.commutes a).symm.trans ((congrArg ψ hab).trans (ψ.commutes b))
  · intro b
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      ((hA.isIntegral b).map ψ)
    exact ⟨a, hψ ((ψ.commutes a).trans ha)⟩

/-- The canonical identification of the valuation ring with the global
functions on a regular proper model. -/
noncomputable def regularProperModelGlobalSectionsIso
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i) :
    CommRingCat.of R ≅ Γ(X, ⊤) :=
  have := regularProperModel_globalSections_isIso c x i hc hmodel
  asIso ((Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop)

/-- Every geometric fibre of a regular proper model of a smooth proper geometrically
connected curve is connected, by Stein factorization. -/
theorem regularProperModel_geometricallyConnected
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i) :
    GeometricallyConnected x := by
  let : IsProper x := hmodel.2.1
  have := regularProperModel_globalSections_isIso c x i hc hmodel
  let : IsIso x.steinFactorizationBase := by
    unfold Scheme.Hom.steinFactorizationBase
    infer_instance
  rw [← Scheme.toSpecΓ_steinFactorizationBase x]
  refine ⟨fun L _ y W a b hw ↦ ?_⟩
  let e := x.steinFactorizationBase
  have he : IsPullback (y ≫ inv e) (𝟙 _) e y :=
    IsPullback.of_vert_isIso ⟨by simp [e]⟩
  have hcomm : a ≫ X.toSpecΓ = b ≫ y ≫ inv e := by
    rw [← cancel_mono e]
    simpa [e, Category.assoc] using hw.w
  have hp := (he.paste_vert_iff hcomm).mp (by simpa only [Category.comp_id] using hw)
  exact x.steinFactorization_affine.2.2.1.geometrically_connectedSpace _ _ _ hp

open Langlands.AlgebraicGeometry in
/-- The total scheme of a regular proper model of a smooth proper geometrically
connected curve is integral. -/
theorem regularProperModel_isIntegral
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i) :
    IsIntegral X := by
  let : IsRegular X := hmodel.1
  let : IsProper x := hmodel.2.1
  let : Flat x := hmodel.2.2.1
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  let : LocallyOfFinitePresentation x :=
    NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing x
  let : GeometricallyConnected x := regularProperModel_geometricallyConnected c x i hc hmodel
  let : ConnectedSpace X := GeometricallyConnected.connectedSpace x x.isOpenMap
  exact IsRegular.isIntegral X

open Langlands.AlgebraicGeometry TopologicalSpace in
/-- Every irreducible component of a fibre of a regular proper model of a
smooth proper geometrically connected curve has dimension one. -/
theorem regularProperModel_fibre_component_dim
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)
    (s : Spec (.of R)) (Z : Set (x.fiber s)) (hZ : Z ∈ irreducibleComponents (x.fiber s)) :
    topologicalKrullDim Z = 1 := by
  obtain ⟨hreg, hxproper, hxflat, hi⟩ := hmodel
  obtain ⟨hcsm, hcproper, hcconn⟩ := hc
  let : IsProper x := hxproper
  let : Flat x := hxflat
  let : IsProper c := hcproper
  let : GeometricallyConnected c := hcconn
  let : SmoothOfRelativeDimension 1 c := hcsm
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : IsRegular C := IsRegular.of_smooth c
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  let : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton c
  let : IrreducibleSpace C := IsRegular.irreducibleSpace C
  let : LocallyOfFinitePresentation x :=
    NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing x
  let : IsIntegral X :=
    regularProperModel_isIntegral c x i ⟨hcsm, hcproper, hcconn⟩
      ⟨hreg, hxproper, hxflat, hi⟩
  let g := Spec.algebraMap R K
  let : IsOpenImmersion g := isOpenImmersion_spec_fractionRing_of_dvr R K
  let : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hi.flip inferInstance
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range i :=
    ((genericPoint_spec X).mem_open_set_iff i.isOpenEmbedding.isOpen_range).mpr
      ⟨_, trivial, Classical.arbitrary C, rfl⟩
  have hη : x (genericPoint X) = g (c z) := by
    rw [← hz]
    exact congrArg (fun f : C ⟶ Spec (.of R) ↦ f z) hi.w
  let e : C ≃ₜ x.fiber (x (genericPoint X)) :=
    hη.symm ▸ specifiedFibreHomeomorph hi (c z)
  have hdimC : topologicalKrullDim C = 1 := by
    exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension c 1
  have hlocalC (a : C) : stacksTopologicalKrullDimAt C a = 1 := by
    obtain ⟨Z', hZ', _, hD⟩ :=
      exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt K C c a
    have hU : Z' = Set.univ := by
      rw [irreducibleComponents_eq_singleton] at hZ'
      exact Set.mem_singleton_iff.mp hZ'
    rw [hU, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ C).isHomeomorph,
      hdimC] at hD
    exact hD.symm
  have hlocalη : stacksTopologicalKrullDimAt (x.fiber (x (genericPoint X)))
      (x.asFiber (genericPoint X)) = 1 :=
    (topologicalKrullDimAt_eq_of_homeomorph e.symm _).trans (hlocalC _)
  let y := (genericPoints.ofComponent ⟨Z, hZ⟩).1
  have hy : y ∈ genericPoints (x.fiber s) := (genericPoints.ofComponent ⟨Z, hZ⟩).2
  have hloc_eq {a : X} {t : Spec (.of R)} (hat : x a = t) (b : x.fiber t)
      (hb : x.fiberι t b = a) :
      stacksTopologicalKrullDimAt (x.fiber (x a)) (x.asFiber a) =
        stacksTopologicalKrullDimAt (x.fiber t) b := by
    subst t
    rw [show x.asFiber a = b from (x.fiberι _).isEmbedding.injective (by simpa using hb.symm)]
  have hloc := topologicalKrullDimAt_fiber_eq_of_specialization_of_mem_genericPoints x
    (genericPoint_specializes (x.fiberι s y)) (mem_genericPoints_asFiber_fiberι x s y hy)
  have hys : x (x.fiberι s y) = s := (x.fiberHomeo s y).2
  rw [hlocalη, hloc_eq hys y rfl] at hloc
  let : LocallyOfFiniteType (x.fiberToSpecResidueField s) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd x ((Spec (.of R)).fromSpecResidueField s)))
  have hdim := topologicalKrullDimAt_eq_closure_of_mem_genericPoints
    ((Spec (.of R)).residueField s) (x.fiberToSpecResidueField s) y hy
  rw [(genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩).def] at hdim
  exact hdim.symm.trans hloc.symm

end Langlands.AbelianScheme
