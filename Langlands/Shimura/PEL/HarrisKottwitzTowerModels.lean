import Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel
import Langlands.AbelianScheme.NumberFieldComponentPlaceModels
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite

/-! # Common models at a place of finitely many Harris levels and étale tower maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Cohomology EtaleInverseImage
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale

open EtaleDerivedSections Langlands.Shimura.PEL.HarrisKottwitz

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "representativeAt" => cmUniversalRepresentative D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

set_option hygiene false in
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

local notation "tower" => representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})

local notation "coefficientSystemAt(" U ", " hR ", " ℓ ")" => cmHarrisCoefficientSystem D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
  (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry hR

/-- **The coefficient model on the coproduct of given component models.** At a
place `v` above `p` and for `ℓ ≠ p`, given smooth proper models `𝒳 c` over the
trait at `v` of the components of the level scheme, with generic-fibre pullback
squares and abelian schemes whose restrictions are the representative abelian
schemes, the full torsion coefficient diagram extends to a coefficient model
whose model is the coproduct `∐ 𝒳` over the trait, with generic inclusion the
morphism `coproductModelMap` induced by the component inclusions. -/
theorem exists_cmHarrisCoefficientModel_on_componentCoproduct (U : SmallCMLevel D)
    (hRigid : CMGeometricCoarseRigidity D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor U.obj)
    {p : Global.FinitePlace ℚ} (v : FinitePlacesAbove F p) (ℓ : Global.FinitePlace ℚ)
    (hℓ : ℓ ≠ p) [Finite (_root_.ConnectedComponents ((chosen) U).base.obj.left)]
    (𝒳 : _root_.ConnectedComponents ((chosen) U).base.obj.left → Scheme.{0})
    (f : ∀ c, 𝒳 c ⟶ Spec (.of (CMIntegralTraitRing v.1)))
    (j : ∀ c, componentScheme ((chosen) U).base.obj.left c ⟶ 𝒳 c)
    (hsm : ∀ c, Smooth (f c)) (hpr : ∀ c, IsProper (f c))
    (hpb : ∀ c, IsPullback (j c) (componentι ((chosen) U).base.obj.left c ≫
      ((chosen) U).base.obj.hom) (f c) (cmIntegralTraitGenericMap v.1))
    (B : ∀ c, AbelianScheme (𝒳 c))
    (hB : letI := auxiliaryStarRing D C
      ∀ c, Nonempty ((baseChange (j c)).obj (B c) ≅
        (representativeAt ((chosen) U) c).1.actionObj.abelianScheme)) :
    ∃ M : CMHarrisCoefficientModel v.1 ((tower).obj U) coefficientSystemAt(U, hRigid, ℓ),
      ∃ e : M.model ≅ Over.mk (Sigma.desc f),
        M.genericInclusion ≫ e.hom.left =
          coproductModelMap (componentCoproductIsColimit ((chosen) U).base.obj.left) j := by
  let := auxiliaryStarRing D C
  let hX := componentCoproductIsColimit ((chosen) U).base.obj.left
  let jtot := coproductModelMap hX j
  let ftot := Sigma.desc f
  have hptot : IsPullback jtot ((tower).obj U).hom ftot (cmIntegralTraitGenericMap v.1) :=
    isPullback_coproductModelMap hX j ((chosen) U).base.obj.hom _ f hpb
  have hsmTot : Smooth ftot := FiniteCoproduct.smooth_sigmaDesc 𝒳 f hsm
  have hv : ∀ n : ℕ,
      (((Rat.HeightOneSpectrum.primesEquiv ℓ).val ^ n : ℕ) : 𝓞 F) ∉ v.1.asIdeal :=
    Global.natCast_pow_not_mem_of_liesOver hℓ (Rat.HeightOneSpectrum.prime_natGenerator ℓ)
      ((Global.natCast_mem_asIdeal_iff_natGenerator_dvd ℓ _).2 dvd_rfl) v.1 v.2
  have hstage (r : ℕᵒᵖ) :
      ∃ M : ModuleSheaf (∐ 𝒳) (HarrisCoefficientIntegers K ℓ),
        IsFiniteLocallyConstantEtaleSheaf M ∧ (harrisCoefficientPrime ℓ ^ r.unop) • 𝟙 M = 0 ∧
          Nonempty ((inverseImage jtot (HarrisCoefficientIntegers K ℓ)).obj M ≅
            (coefficientSystemAt(U, hRigid, ℓ)).obj r) := by
    have hext (c : _root_.ConnectedComponents ((chosen) U).base.obj.left) :=
      haveI := hsm c
      exists_cmHarrisCoefficientTorsor_component_extension D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry U
        hRigid ℓ (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) r.unop c hv
        (f c) (j c) (hpb c) (B c) (hB c).some
    choose T hT he using hext
    let P := cmHarrisCoefficientTorsor D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U existence geometry hRigid ρ ℓ (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ) r.unop
    have : Finite (SmallCMResidualGroup D U (cmHarrisCoefficientLevel D ρ ℓ U
        (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) r.unop)) := P.property.1
    have hTtot := sigmaTorsor_isFiniteGeometricTorsor T hT
    let a := sigmaComparison hX T j jtot (ι_coproductModelMap hX j) P.val (fun c => (he c).some)
    let M := (cmHarrisCoefficientDiagram D ρ ℓ U (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ)).action r
    have : Finite M.V := cmHarrisCoefficientDiagram_finite D ρ ℓ U (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ) r
    refine ⟨(etaleAssociatedFunctor (∐ 𝒳) (sigmaTorsor T)).obj M,
      etaleAssociated_isFiniteLocallyConstant (sigmaTorsor T) hTtot M,
      etaleAssociated_nsmul_id_eq_zero (sigmaTorsor T) M _ ?_,
      ⟨etaleAssociatedInverseImageIso _ jtot (sigmaTorsor T) hTtot P.val P.property a M⟩⟩
    exact Langlands.Coefficients.AdicSystem.powerReduction_nsmul_id_eq_zero
      (harrisCoefficientScalarIdeal K ℓ (harrisCoefficientPrime ℓ)) (harrisCoefficientPrime ℓ)
      (Ideal.mem_span_singleton_self _) r.unop _
  choose M hM hAnn he using hstage
  have : IsOpenImmersion jtot := isOpenImmersion_of_isPullback_trait ftot hptot
  have : IsLocallyNoetherian (∐ 𝒳) := isLocallyNoetherian_of_smooth_trait ftot
  have hN := hasNormalStalks_of_smooth_trait ftot
  have hj := TraitModel.dense_range_of_isPullback hptot
  let e (r : ℕᵒᵖ) := (he r).some
  refine ⟨⟨Over.mk ftot, jtot, hsmTot, FiniteCoproduct.isProper_sigmaDesc 𝒳 f hpr, hptot,
    finiteLocallyConstantDiagramExtension hN jtot hj coefficientSystemAt(U, hRigid, ℓ) M hM e, hM,
    fun r => harrisCoefficientPrime ℓ ^ r.unop, hAnn, ?_,
    finiteLocallyConstantDiagramExtensionIso hN jtot hj coefficientSystemAt(U, hRigid, ℓ) M hM e⟩,
    Iso.refl _, ?_⟩
  · exact fun r => Global.natCast_pow_not_mem_of_liesOver hℓ (harrisCoefficientPrime_prime ℓ)
      (harrisCoefficientPrime_mem ℓ) v.1 v.2 r.unop
  · exact Category.comp_id _

/-- Smooth proper models over the trait at a place `v` of finitely many Harris
level schemes `lev i`, with finite étale models of given maps of levels
`k a : lev (src a) ⟶ lev (tgt a)` and, for every coefficient prime `ℓ` away from
the rational prime `p` below `v`, coefficient models of the full torsion diagrams
on the same schemes. -/
structure CMHarrisTowerModels {I α : Type} (lev : I → SmallCMLevel D)
    (hRigid : ∀ i, CMGeometricCoarseRigidity D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor
      (lev i).obj)
    (src tgt : α → I) (k : ∀ a, lev (src a) ⟶ lev (tgt a))
    {p : Global.FinitePlace ℚ} (v : FinitePlacesAbove F p) where
  /-- The model of each level scheme over the trait at `v`. -/
  model : I → Over (Spec (.of (CMIntegralTraitRing v.1)))
  /-- The inclusion of each level scheme into its model. -/
  genericInclusion : ∀ i, ((tower).obj (lev i)).left ⟶ (model i).left
  smooth : ∀ i, Smooth (model i).hom
  proper : ∀ i, IsProper (model i).hom
  /-- Each level scheme is the generic fibre of its model. -/
  genericPullback : ∀ i, IsPullback (genericInclusion i) ((tower).obj (lev i)).hom
    (model i).hom (cmIntegralTraitGenericMap v.1)
  /-- The model of the map of level schemes given by `k a`. -/
  arrow : ∀ a, model (src a) ⟶ model (tgt a)
  etale : ∀ a, Etale (arrow a).left
  finite : ∀ a, IsFinite (arrow a).left
  /-- On generic fibres, `arrow a` is the map of level schemes given by `k a`. -/
  genericInclusion_arrow : ∀ a, genericInclusion (src a) ≫ (arrow a).left =
    ((tower).map (k a)).left ≫ genericInclusion (tgt a)
  /-- For every coefficient prime `ℓ ≠ p`, the full torsion diagram at each level
  extends to a coefficient model on the same model scheme. -/
  coefficientModel : ∀ (i : I) (ℓ : Global.FinitePlace ℚ), ℓ ≠ p →
    ∃ M : CMHarrisCoefficientModel v.1 ((tower).obj (lev i))
        coefficientSystemAt(lev i, hRigid i, ℓ),
      ∃ e : M.model ≅ model i, M.genericInclusion ≫ e.hom.left = genericInclusion i

/-- **Common models at a place of finitely many Harris levels.** Let finitely
many small levels `lev i`, each with the rigidity used to build its torsion
coefficient system, and finitely many morphisms `k a : lev (src a) ⟶ lev (tgt a)`
of levels whose maps of level schemes are étale be given. Outside a finite set of
rational primes, at each place `v` of `F` above such a prime `p`, there is a
`CMHarrisTowerModels` family: smooth proper models of the level schemes over the
trait at `v` with generic-fibre pullback squares, finite étale morphisms of
models over the trait restricting to the level-scheme maps on generic fibres,
and, for every coefficient prime `ℓ ≠ p`, coefficient models of the full torsion
diagrams on the same models. -/
theorem exists_cmHarrisTowerModels {I : Type} [Finite I] (lev : I → SmallCMLevel D)
    (hRigid : ∀ i, CMGeometricCoarseRigidity D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor
      (lev i).obj)
    {α : Type} [Finite α] (src tgt : α → I) (k : ∀ a, lev (src a) ⟶ lev (tgt a))
    (hk : ∀ a, Etale ((tower).map (k a)).left) :
    ∃ S₀ : Finset (Global.FinitePlace ℚ), ∀ p : Global.FinitePlace ℚ, p ∉ S₀ →
      ∀ v : FinitePlacesAbove F p,
        Nonempty (CMHarrisTowerModels D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q ρ existence geometry lev hRigid
          src tgt k v) := by
  let := auxiliaryStarRing D C
  let X : I → Over (Spec (.of F)) := fun i => ((chosen) (lev i)).base.obj
  have hfin : ∀ i, Finite (_root_.ConnectedComponents (X i).left) := fun i =>
    cmLevelRepresentation_finite_connectedComponents D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor ((chosen) (lev i))
  have hsp : ∀ i c, Smooth (componentOver (X i) c).hom ∧ IsProper (componentOver (X i) c).hom :=
    fun i c => cmLevelRepresentation_component_smooth_proper D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor ((chosen) (lev i)) c
  let Ab : ∀ i c, AbelianScheme (componentScheme (X i).left c) := fun i c =>
    (representativeAt ((chosen) (lev i)) c).1.actionObj.abelianScheme
  let g : ∀ a, X (src a) ⟶ X (tgt a) := fun a => (tower).map (k a)
  obtain ⟨S, hS⟩ := exists_componentPlaceModels_with_etaleMaps X hsp Ab src tgt g hk
  obtain ⟨S₀, hS₀⟩ := Global.exists_finset_not_liesOver (fun _ : Unit => S)
  refine ⟨S₀, fun p hp v => ?_⟩
  obtain ⟨𝒳, pm, j, B, Fc, hobj, harr⟩ := hS v.1 (hS₀ p hp v ())
  let hX : ∀ i, IsColimit (Cofan.mk (X i).left (componentι (X i).left)) := fun i =>
    componentCoproductIsColimit (X i).left
  let ι : ∀ i, (X i).left ⟶ ∐ 𝒳 i := fun i => coproductModelMap (hX i) (j i)
  let Φ₀ : ∀ a, ∐ 𝒳 (src a) ⟶ ∐ 𝒳 (tgt a) := fun a =>
    Sigma.desc fun c => Fc a c ≫ Sigma.ι (𝒳 (tgt a)) (componentMap (g a).left c)
  have hΦ₀ : ∀ a, Φ₀ a ≫ Sigma.desc (pm (tgt a)) = Sigma.desc (pm (src a)) := fun a => by
    refine Sigma.hom_ext _ _ fun c => ?_
    simp only [Φ₀, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]
    exact (harr a c).2.2.1
  have hsmY : ∀ i, Smooth (Sigma.desc (pm i)) := fun i =>
    FiniteCoproduct.smooth_sigmaDesc (𝒳 i) (pm i) fun c => (hobj i c).1
  have hprY : ∀ i, IsProper (Sigma.desc (pm i)) := fun i =>
    FiniteCoproduct.isProper_sigmaDesc (𝒳 i) (pm i) fun c => (hobj i c).2.1
  have hE : ∀ a, Etale (Φ₀ a) := fun a =>
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun c =>
      haveI := (harr a c).1
      inferInstance
  have hF : ∀ a, IsFinite (Φ₀ a) := fun a => by
    have : IsProper (Φ₀ a ≫ Sigma.desc (pm (tgt a))) := by
      rw [hΦ₀ a]
      exact hprY (src a)
    have : IsProper (Φ₀ a) := IsProper.of_comp (Φ₀ a) (Sigma.desc (pm (tgt a)))
    have := hE a
    have : LocallyQuasiFinite (Φ₀ a) := Langlands.AlgebraicGeometry.locallyQuasiFinite_of_etale _
    exact IsFinite.of_isProper_of_locallyQuasiFinite _
  refine ⟨{
    model := fun i => Over.mk (Sigma.desc (pm i))
    genericInclusion := ι
    smooth := hsmY
    proper := hprY
    genericPullback := fun i => isPullback_coproductModelMap (hX i) (j i) (X i).hom _ (pm i)
      fun c => (hobj i c).2.2.1
    arrow := fun a => Over.homMk (Φ₀ a) (hΦ₀ a)
    etale := hE
    finite := hF
    genericInclusion_arrow := fun a => ?_
    coefficientModel := fun i ℓ hℓ => ?_ }⟩
  · refine Cofan.IsColimit.hom_ext (hX (src a)) _ _ fun c => ?_
    change componentι (X (src a)).left c ≫ ι (src a) ≫ Φ₀ a =
      componentι (X (src a)).left c ≫ (g a).left ≫ ι (tgt a)
    simp only [ι, ι_coproductModelMap_assoc, Φ₀, Sigma.ι_comp_desc]
    rw [← componentHom_ι_assoc, ι_coproductModelMap, ← reassoc_of% (harr a c).2.2.2]
  · have := hfin i
    exact exists_cmHarrisCoefficientModel_on_componentCoproduct D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      (lev i) (hRigid i) v ℓ hℓ (𝒳 i) (pm i) (j i) (fun c => (hobj i c).1)
      (fun c => (hobj i c).2.1) (fun c => (hobj i c).2.2.1) (B i) (fun c => (hobj i c).2.2.2)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
