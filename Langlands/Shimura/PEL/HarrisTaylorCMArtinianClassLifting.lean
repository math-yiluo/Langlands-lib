import Langlands.Shimura.PEL.HarrisTaylorCMArtinianReduction
import Langlands.Shimura.PEL.HarrisTaylorCMArtinianPolarizedLiftingProof

/-! # Artinian lifting of rational Harris classes without the division hypothesis -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry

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

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "admissible" => AdmissibleCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "tower" => unpointedClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "Lifts" => NormalizedPolarizedActionLiftsAlong D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "evaluate" => unpointedClassTowerEvaluationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor
local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "dispull" => disconnectedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "componentHom" => componentCMBaseHomTo D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "componentIso" => componentCMBaseInclusionIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "evaluateComponent" => disconnectedClassTowerComponentIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor

private theorem classTowerPresentationEq_surjective (T : Bases)
    {q : T.obj.left ⟶ Spec (.of F)} (hq : q = T.obj.hom)
    (a : HarrisGeometricPoint T.obj.left) (U : HarrisLevel D) :
    Function.Surjective ((classTowerPresentationEq D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor T.property.torsionUnits T.property.pairAdditivity
      hq (rfl : a.hom = a.hom) a.finiteFibers a.finiteFibers).app U) := by
  subst q
  exact Function.surjective_id

private theorem unpointedClassTowerPullback_surjective_of_normalizedPolarizedActionLifts
    {S T : Bases} (f : T ⟶ S) (a : HarrisGeometricPoint T.obj.left)
    (hLift : Lifts f.hom.left S.obj.hom)
    (hα : Function.Surjective (fundamentalGroupMap f.hom.left a.hom
      (a.comp f.hom.left).hom rfl a.finiteFibers (a.comp f.hom.left).finiteFibers))
    (U : HarrisLevel D) : Function.Surjective ((pull f).app U) := by
  let b := f.hom.left
  let aS := a.comp b
  let duals := unpointedPullbackDualData D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality f
  let pointPull := geometricFamilyPointPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor b S.obj.hom T.obj.hom (Over.w f.hom)
    S.property.lieNaturality S.property.torsionUnits T.property.torsionUnits duals
    S.property.pairAdditivity T.property.pairAdditivity a
  have hPoint := classBaseChange_surjective_of_normalizedPolarizedActionLifts D C
    preservation composition unitCoherence associativity comparison symmetry stability
    square universality dualityNaturality polarizationStability compatibility h htor
    b S.obj.hom a.hom a.finiteFibers aS.finiteFibers S.property.torsionUnits
    T.property.torsionUnits duals S.property.lieNaturality S.property.pairAdditivity
    T.property.pairAdditivity hLift hα U
  have hPointPull : Function.Surjective (pointPull.app U) := by
    dsimp only [pointPull, geometricFamilyPointPullback]
    rw [classTowerBaseChangeAlong_eq D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor b S.obj.hom T.obj.hom aS.hom a.hom
      (Over.w f.hom) rfl aS.finiteFibers a.finiteFibers S.property.lieNaturality
      S.property.torsionUnits T.property.torsionUnits duals S.property.pairAdditivity
      T.property.pairAdditivity aS.finiteFibers]
    simp only [classTowerPresentationEq_refl, Category.id_comp, NatTrans.comp_app]
    exact (classTowerPresentationEq_surjective D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor
      T (Over.w f.hom) a U).comp hPoint
  let eS := ((evaluate S aS).app U).toEquiv
  let eT := ((evaluate T a).app U).toEquiv
  intro y
  obtain ⟨x, hx⟩ := hPointPull (eT y)
  refine ⟨eS.symm x, eT.injective ?_⟩
  have heval := congrArg (fun k : tower S ⟶ _ => k.app U (eS.symm x))
    (unpointedClassTowerPullback_evaluation D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor f a)
  change eT ((pull f).app U (eS.symm x)) = pointPull.app U (eS (eS.symm x)) at heval
  rw [heval, eS.apply_symm_apply, hx]

private theorem disconnectedClassTowerPullback_surjective_of_connected
    {X Y : DisBases} (hX : admissible X.obj) (hY : admissible Y.obj) (f : Y ⟶ X)
    (U : HarrisLevel D) (hSurj : Function.Surjective ((pull
      (ObjectProperty.homMk f.hom : (⟨Y.obj, hY⟩ : Bases) ⟶ (⟨X.obj, hX⟩ : Bases))).app U)) :
    Function.Surjective ((dispull f).app U) := by
  let : ConnectedSpace X.obj.left := hX.connected
  let : ConnectedSpace Y.obj.left := hY.connected
  let f' : (⟨Y.obj, hY⟩ : Bases) ⟶ (⟨X.obj, hX⟩ : Bases) :=
    ObjectProperty.homMk f.hom
  let c := _root_.ConnectedComponents.mk (Classical.arbitrary Y.obj.left)
  let d := componentMap f.hom.left c
  let iX := componentIso X hX d
  let iY := componentIso Y hY c
  let k := componentHom f c d rfl
  have hw : k ≫ iX.hom = iY.hom ≫ f' := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    change componentHomTo f.hom.left c d rfl ≫
      (componentInclusionIso X.obj.left d).hom =
      (componentInclusionIso Y.obj.left c).hom ≫ f.hom.left
    rw [componentInclusionIso_hom, componentInclusionIso_hom, componentHomTo_ι]
  have hk : k = (iY.hom ≫ f') ≫ iX.inv := (iX.eq_comp_inv).mpr hw
  have hComponent : Function.Surjective ((pull k).app U) := by
    rw [hk, ← unpointedClassTowerPullback_comp, ← unpointedClassTowerPullback_comp]
    let P := unpointedClassTowerPresheaf D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor
    exact ((P.mapIso iY.op).app U).toEquiv.surjective.comp
      (hSurj.comp ((P.mapIso iX.symm.op).app U).toEquiv.surjective)
  let eX := ((evaluateComponent X d).app U).toEquiv
  let eY := ((evaluateComponent Y c).app U).toEquiv
  intro y
  obtain ⟨z, hz⟩ := hComponent (eY y)
  refine ⟨eX.symm z, eY.injective ?_⟩
  change (pull k).app U (eX (eX.symm z)) = eY y
  rw [eX.apply_symm_apply, hz]

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem admissibleArtinianSpec {B : Type} [CommRing B] [IsLocalRing B]
    [IsArtinianRing B] (β : Spec (.of B) ⟶ Spec (.of F)) : admissible (Over.mk β) := by
  let : ConnectedSpace (Over.mk β).left := by
    change ConnectedSpace (PrimeSpectrum B)
    have h : (Set.univ : Set (PrimeSpectrum B)).Subsingleton :=
      Set.subsingleton_univ_iff.mpr inferInstance
    exact connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, h.isPreconnected⟩
  let : IsLocallyNoetherian (Over.mk β).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of B)))
  apply (admissibleCMBase_iff_dualGeometry D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (Over.mk β)).mpr
  intro Q
  exact ⟨relativeDualSchemeExistence _ Q,
    relativeDualSchemeGeometry _ Q (relativeDualSchemeExistence _ Q)⟩

local notation "test" => specTest D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality
local notation "testMap" => specTestMap D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality

local notation "Pos" base => PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := base)

/-- Artinian lifting of normalized positive polarized rational actions, for an arbitrary
central simple algebra with unitary involution: along every surjection `φ : R' → R` of local
Artinian rings whose kernel is killed by the maximal ideal of `R'`, every positive polarized
rational action over `Spec R` satisfying the determinant condition lifts to `Spec R'`, with
reduction equivariantly rationally isometric to the given one. This is the body of
`DivisionCMPolarizedActionArtinianLiftingStatement` without its hypothesis `D.IsDivision`. -/
def CMPolarizedActionArtinianLiftingStatement : Prop :=
  have := ‹IsCMField L›;
  letI := auxiliaryStarRing D C
  ∀ (R' R : Type) [CommRing R'] [CommRing R] [IsLocalRing R'] [IsLocalRing R]
    [IsArtinianRing R'] [IsArtinianRing R] (φ : R' →+* R), Function.Surjective φ →
    maximalIdeal R' * RingHom.ker φ = ⊥ →
    ∀ β : Spec (.of R') ⟶ Spec (.of F),
      let b := Spec.map (CommRingCat.ofHom φ)
      ∀ Y : Pos (Spec (.of R)),
        D.HarrisTaylorCMDeterminantDimensionCondition C (b ≫ β)
          Y.actionObj.abelianScheme Y.actionObj.action →
        ∃ X : Pos (Spec (.of R')),
          ∃ e : (RationalAlgebraAction.pullback b).obj X.actionObj ≅ Y.actionObj,
            PositivePolarizedActionIsometricReduction D C preservation composition
              unitCoherence associativity comparison symmetry stability square universality
              b X Y e

local notation "P" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationBaseChange

omit [IsCMField F] in
/-- The abelian-scheme lifting theorem and the filtered de Rham comparison give Artinian
lifting of positive polarized rational actions; the argument is that of
`divisionCMPolarizedActionArtinianLifting_of_cohomology`, which does not use that the algebra
is a division algebra. -/
theorem cmPolarizedActionArtinianLifting_of_cohomology
    (hAb : AbelianArtinianLiftingStatement.{0}) (hComp : ArtinianPolarizationCohomologyStatement P) :
    CMPolarizedActionArtinianLiftingStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality := by
  classical
  let := auxiliaryStarRing D C
  unfold CMPolarizedActionArtinianLiftingStatement
  dsimp only
  intro R' R _ _ _ _ _ _ φ hφ hker β Y _
  let : Algebra ℚ R' := ((Spec.preimage β).hom.comp (algebraMap ℚ F)).toAlgebra
  let : FiniteDimensional F A := D.finite
  let : FiniteDimensional ℚ A := FiniteDimensional.trans ℚ F A
  let : IsSimpleRing A := D.simple
  let basis := Module.finBasis ℚ A
  apply positivePolarizedAction_lifts_of_integral_map_lifts_elementary D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality φ hφ hker Y basis
  intro m _ g hg
  let J := RingHom.ker φ
  let T := R' ⧸ J
  have hJ : J * J = ⊥ := le_bot_iff.mp
    ((Ideal.mul_mono_left (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ))).trans hker.le)
  let : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top φ)
  let : IsLocalRing T := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let i := quotientPresentationIso φ hφ
  let b := Spec.map (CommRingCat.ofHom φ)
  let q := quotientBaseMap J
  let Q := AbelianScheme.baseChange i.hom
  have hi : i.hom ≫ b = q := quotientPresentationIso_comp φ hφ
  let N : AbelianScheme.baseChange q ≅ AbelianScheme.baseChange b ⋙ Q :=
    eqToIso (congrArg AbelianScheme.baseChange hi.symm) ≪≫ baseChangeCompNatIso b i.hom
  obtain ⟨B, ⟨e⟩⟩ := hAb R' R φ hφ hker Y.actionObj.abelianScheme
  let B₀ := quotientBaseChange J B
  let Y₀ := PolarizedWeilLevel.polarizedPullbackSurjective P i.hom Y
  let e₀ : B₀ ≅ Y₀.actionObj.abelianScheme := N.app B ≪≫ Q.mapIso e
  let W₀ := DualWitness.ofQuasiSeparated B₀
  let Z := transportDvrGenericPolarizedAction P Y₀ B₀ W₀ e₀
  let k := transportDvrGenericActionIso P Y₀ B₀ W₀ e₀
  let g₀ (j : Fin (Module.finrank ℚ A)) : B₀ ⟶ B₀ := e₀.hom ≫ Q.map (g j) ≫ e₀.inv
  have hgEq (j : Fin (Module.finrank ℚ A)) : g₀ j ≫ e₀.hom = e₀.hom ≫ Q.map (g j) := by
    simp [g₀]
  have hg₀ (j : Fin (Module.finrank ℚ A)) : homToHom0 (g₀ j) = m • (Z.actionObj.action (basis j)).asHom := by
    let Y' := Y₀.actionObj.abelianScheme
    let eQ := (rationalization (Spec (CommRingCat.of T))).mapIso e₀
    have hconj : comp0 B₀ B₀ Y' (Z.actionObj.action (basis j)).asHom eQ.hom =
        comp0 B₀ Y' Y' eQ.hom (Y₀.actionObj.action (basis j)).asHom :=
      RationalAlgebraAction.intertwines k.hom _
    have hbase : homToHom0 (Q.map (g j)) = m • (Y₀.actionObj.action (basis j)).asHom := by
      let bc := rationalBaseChangeHom i.hom (A := Y.actionObj.abelianScheme) (B := Y.actionObj.abelianScheme)
      calc
        _ = bc (homToHom0 (g j)) := (rationalBaseChangeHom_ofHom i.hom (g j)).symm
        _ = bc (m • (Y.actionObj.action (basis j)).asHom) := congrArg bc (hg j)
        _ = _ := map_zsmul bc m _
    apply (cancel_mono eQ.hom).mp
    change comp0 B₀ B₀ Y' (homToHom0 (g₀ j)) (homToHom0 e₀.hom) =
      comp0 B₀ B₀ Y' (m • (Z.actionObj.action (basis j)).asHom) (homToHom0 e₀.hom)
    calc
      _ = homToHom0 (g₀ j ≫ e₀.hom) := comp0_homToHom0 _ _
      _ = homToHom0 (e₀.hom ≫ Q.map (g j)) := congrArg homToHom0 (hgEq j)
      _ = comp0 B₀ Y' Y' eQ.hom (homToHom0 (Q.map (g j))) := (comp0_homToHom0 _ _).symm
      _ = m • comp0 B₀ Y' Y' eQ.hom (Y₀.actionObj.action (basis j)).asHom :=
        (congrArg (comp0 B₀ Y' Y' eQ.hom) hbase).trans (map_zsmul (comp0 B₀ Y' Y' eQ.hom) m _)
      _ = _ := (congrArg (m • ·) hconj.symm).trans
        (map_zsmul ((comp0 B₀ B₀ Y').flip eQ.hom) m _).symm
  let : CompactSpace B.X.left := QuasiCompact.compactSpace_of_compactSpace B.X.hom
  let U := B.X.left.affineCover.finiteSubcover
  have hU (j : U.I₀) : IsAffineOpen ((U.f j).opensRange) := by
    let : IsAffine (U.X j) := by
      dsimp only [U, Scheme.OpenCover.finiteSubcover_X]
      infer_instance
    exact isAffineOpen_opensRange (U.f j)
  let V := affineCoverOfOpens (fun j => (U.f j).opensRange) hU U.iSup_opensRange
  let : Finite V.I₀ := inferInstanceAs (Finite U.I₀)
  let V' := inversionCover B V
  have hRos : ∀ a, comp0 B₀ B₀ (W₀.dual P) (Z.actionObj.action a).asHom (homToHom0 Z.polarization) =
      comp0 B₀ (W₀.dual P) (W₀.dual P) (homToHom0 Z.polarization)
        (W₀.dualEndomorphismHom0 P (Z.actionObj.action (star a)).asHom) := Z.involutionCompatible
  obtain ⟨X, u, WX, lam, hlam, f, hf⟩ := exists_marked_polarizedIntegralLifts_of_cohomology P J hJ hker B V'
    (swapChart V ι[B.X].left) (doubledCover_le_preimage V ι[B.X].left (inversion_left_sq B))
    (swapChart_swapChart V ι[B.X].left) W₀ Z.polarization Z.actionObj.action hComp Z.isPolarization
    hRos basis (fun _ => m) g₀ hg₀
  let WY := Y.dualWitness P
  let WY₀ := WY.pullback P i.hom
  let WX₀ := WX.pullback P q
  have hPolarization : WX.pullbackMap P q WX₀ lam = DualWitness.transportMap P (u ≪≫ e₀) WX₀ WY₀
      (WY.pullbackMap P i.hom WY₀ Y.polarization) := by
    rw [hlam]
    change DualWitness.transportMap P u WX₀ W₀ (DualWitness.transportMap P e₀ W₀ WY₀
        (WY.pullbackMap P i.hom WY₀ Y.polarization)) = _
    simp only [DualWitness.transportMap, Iso.trans_hom, Category.assoc, WX₀.map_comp P W₀ WY₀]
  have hf' (j : Fin (Module.finrank ℚ A)) :
      (AbelianScheme.baseChange q).map (f j) ≫ (u ≪≫ e₀).hom = (u ≪≫ e₀).hom ≫ Q.map (g j) := by
    rw [Iso.trans_hom, ← Category.assoc, hf j, Category.assoc, hgEq j, Category.assoc]
  obtain ⟨e', hPolarization', hf''⟩ := integral_lift_equations_change_reduction b P i hi X Y.actionObj.abelianScheme
    (u ≪≫ e₀) WX WX₀ WY lam Y.polarization hPolarization f g hf'
  exact ⟨X, e', WX, WX.pullback P b, lam, hPolarization', f, hf''⟩


omit [IsCMField F] in
/-- **Artinian lifting of positive polarized rational actions**, for every central simple
algebra with unitary involution, from the filtered Poincaré tensor comparison
`artinianPoincareTensor` and the abelian-scheme lifting theorem `abelianArtinianLifting`. -/
theorem cmPolarizedActionArtinianLifting :
    CMPolarizedActionArtinianLiftingStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality :=
  cmPolarizedActionArtinianLifting_of_cohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality abelianArtinianLifting
    (artinianPolarizationCohomology_of_poincareTensor P (artinianPoincareTensor _))

/-- Lifts of positive polarized actions give the lifting property of normalized polarized
actions along a test morphism of Artinian spectra used by the class tower; the argument is
that of `normalizedPolarizedActionLiftsAlong_spec_of_geometric`. -/
theorem normalizedPolarizedActionLiftsAlong_spec
    {R' R : Type} [CommRing R'] [CommRing R] [IsLocalRing R'] [IsLocalRing R]
    [IsArtinianRing R'] [IsArtinianRing R] (φ : R' →+* R) (hφ : Function.Surjective φ)
    (hker : maximalIdeal R' * RingHom.ker φ = ⊥) (β : Spec (.of R') ⟶ Spec (.of F)) :
    Lifts (Spec.map (CommRingCat.ofHom φ)) β := by
  let := auxiliaryStarRing D C
  let b := Spec.map (CommRingCat.ofHom φ)
  intro Y hGood hNum
  have hNormalized := (determinantDimensionCondition_iff D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality (b ≫ β) Y).mpr
    ⟨hGood, hNum⟩
  obtain ⟨X, e, hIsometry⟩ := cmPolarizedActionArtinianLifting D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    R' R φ hφ hker β Y hNormalized
  have hLiftNormalized :=
    D.harrisTaylorCMArtinianNormalization C R' R φ hφ β X.actionObj Y.actionObj ⟨e⟩ hNormalized
  obtain ⟨hLiftGood, hLiftNum⟩ := (determinantDimensionCondition_iff D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality β X).mp
    hLiftNormalized
  exact ⟨X, hLiftGood, hLiftNum, e, hIsometry⟩

/-- **Artinian lifting of rational Harris classes at every level.** Let `φ : B' → B` be a
surjection of local Artinian rings whose kernel is killed by the maximal ideal of `B'`, and
`β : Spec B' ⟶ Spec F`. For every Harris level `U`, restriction of classes of the
disconnected class tower from `Spec B'` to `Spec B` is surjective. No division or smallness
hypothesis is used; the argument is that of
`divisionCMArtinianLifting_of_polarizedActionArtinianLifting`. -/
theorem disconnectedClassTowerPullback_specTestMap_surjective
    {B' B : Type} [CommRing B'] [CommRing B] [IsLocalRing B'] [IsLocalRing B]
    [IsArtinianRing B'] [IsArtinianRing B] (φ : B' →+* B) (hφ : Function.Surjective φ)
    (hker : maximalIdeal B' * RingHom.ker φ = ⊥) (β : Spec (CommRingCat.of B') ⟶ Spec (.of F))
    (U : HarrisLevel D) :
    Function.Surjective ((dispull (testMap φ β)).app U) := by
  let b := Spec.map (CommRingCat.ofHom φ)
  let X := test B' β
  let Y := test B (b ≫ β)
  let f : Y ⟶ X := testMap φ β
  have hX : admissible X.obj := admissibleArtinianSpec D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality β
  have hY : admissible Y.obj := admissibleArtinianSpec D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality (b ≫ β)
  apply disconnectedClassTowerPullback_surjective_of_connected D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor hX hY f U
  let Xc : Bases := ⟨X.obj, hX⟩
  let Yc : Bases := ⟨Y.obj, hY⟩
  let f' : Yc ⟶ Xc := ObjectProperty.homMk f.hom
  let a := Classical.arbitrary (HarrisGeometricPoint Yc.obj.left)
  have hLift := normalizedPolarizedActionLiftsAlong_spec D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    φ hφ hker β
  have hα := specArtinianMonodromySurjectivity φ hφ a.hom
    a.finiteFibers (a.comp b).finiteFibers
  exact unpointedClassTowerPullback_surjective_of_normalizedPolarizedActionLifts D C
    preservation composition unitCoherence associativity comparison symmetry stability
    square universality dualityNaturality polarizationStability compatibility h htor
    f' a hLift hα U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
