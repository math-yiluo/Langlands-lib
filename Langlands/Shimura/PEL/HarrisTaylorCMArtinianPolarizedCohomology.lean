import Langlands.Shimura.PEL.HarrisTaylorCMArtinianPolarizedAssembly
import Langlands.AbelianScheme.AbelianArtinianLifting
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianIntegralLiftsFromCohomology
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincarePolarizationComparison
import Langlands.AbelianScheme.PolarizedFiniteLevel.IntegralLiftChangeOfReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness

/-! # The filtered comparison and the Harris polarized lifting property -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

private def polarizedActionPullbackSurjective (P : Prerequisites.{0})
    {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] {D : Type}
    [Ring D] [Algebra ℚ D] [StarRing D] (b : T ⟶ S) [Surjective b]
    (Y : PolarizedWeilLevel.PolarizedAction P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality S D) :
    PolarizedWeilLevel.PolarizedAction P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality T D := by
  let A := Y.actionObj.abelianScheme
  let W := Y.dualWitness P
  let W' := W.pullback P b
  let add := relativeDualSchemeMapAdditivity P.preservation P.stability T _ _ W'.hasDual W'.hasDual
  refine { actionObj := (RationalAlgebraAction.pullback b).obj Y.actionObj
           hasDual := W'.hasDual
           geometry := W'.geometry
           inversePoincare := W'.inverseBundle
           evaluation := W'.evaluation
           dualEndAdditivity := add
           polarization := W.pullbackMap P b W' Y.polarization
           isPolarization := ?_
           faithful := ?_
           involutionCompatible := ?_ }
  · exact P.polarizationBaseChange P.preservation P.square P.universality P.stability
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility
      S T b A W.hasDual W.geometry W.inverseBundle W.evaluation W'.hasDual W'.geometry
      W'.inverseBundle W'.evaluation Y.polarization Y.isPolarization
  · change Function.Injective ((rationalBaseChangeEnd b A).comp Y.actionObj.action)
    intro x y h
    apply Y.faithful
    apply (rationalBaseChangeEndRangeEquiv b A).injective
    exact Subtype.ext h
  · have h := IsInvolutionCompatible.baseChange_of_naturality P.preservation P.stability
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.universality
      P.compatibility b A W.hasDual W.geometry W.inverseBundle W.evaluation W'.hasDual W'.geometry
      W'.inverseBundle W'.evaluation Y.dualEndAdditivity add dualAbelianBaseChangeNaturality
      Y.involutionCompatible
    change IsInvolutionCompatible P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability W'.hasDual add W'.inverseBundle W'.evaluation W'.geometry
      ((rationalBaseChangeEnd b A).toRingHom.comp Y.actionObj.action.toRingHom)
      (rationalDualBaseChangeHom P.preservation P.stability P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.universality P.compatibility b A W.hasDual W.geometry
        W.inverseBundle W.evaluation W'.hasDual W'.geometry W'.inverseBundle W'.evaluation
        (homToHom0 Y.polarization)) at h
    rw [rationalDualBaseChangeHom_homToHom0] at h
    exact h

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

local notation "P" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationBaseChange

omit [IsCMField F] in
/-- The actual abelian-scheme lifting theorem and the filtered de Rham
comparison imply the stated division-case Harris polarized lifting property. -/
theorem divisionCMPolarizedActionArtinianLifting_of_cohomology
    (hAb : AbelianArtinianLiftingStatement.{0}) (hComp : ArtinianPolarizationCohomologyStatement P) :
    DivisionCMPolarizedActionArtinianLiftingStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality := by
  classical
  let := auxiliaryStarRing D C
  unfold DivisionCMPolarizedActionArtinianLiftingStatement
  dsimp only
  intro _ R' R _ _ _ _ _ _ φ hφ hker β Y _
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
  let Q := baseChange i.hom
  have hi : i.hom ≫ b = q := quotientPresentationIso_comp φ hφ
  let N : baseChange q ≅ baseChange b ⋙ Q :=
    eqToIso (congrArg baseChange hi.symm) ≪≫ baseChangeCompNatIso b i.hom
  obtain ⟨B, ⟨e⟩⟩ := hAb R' R φ hφ hker Y.actionObj.abelianScheme
  let B₀ := quotientBaseChange J B
  let Y₀ := polarizedActionPullbackSurjective P i.hom Y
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
      (baseChange q).map (f j) ≫ (u ≪≫ e₀).hom = (u ≪≫ e₀).hom ≫ Q.map (g j) := by
    rw [Iso.trans_hom, ← Category.assoc, hf j, Category.assoc, hgEq j, Category.assoc]
  obtain ⟨e', hPolarization', hf''⟩ := integral_lift_equations_change_reduction b P i hi X Y.actionObj.abelianScheme
    (u ≪≫ e₀) WX WX₀ WY lam Y.polarization hPolarization f g hf'
  exact ⟨X, e', WX, WX.pullback P b, lam, hPolarization', f, hf''⟩

omit [IsCMField F] in
/-- The filtered Poincaré tensor gives division-case Harris polarized lifting
using the underlying abelian-scheme lifting theorem. -/
theorem divisionCMPolarizedActionArtinianLifting_of_poincareTensor
    (hTensor : ArtinianPoincareTensorStatement P) :
    DivisionCMPolarizedActionArtinianLiftingStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality :=
  divisionCMPolarizedActionArtinianLifting_of_cohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality abelianArtinianLifting
    (artinianPolarizationCohomology_of_poincareTensor P hTensor)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
