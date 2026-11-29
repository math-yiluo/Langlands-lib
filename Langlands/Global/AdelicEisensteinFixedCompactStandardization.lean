import Langlands.Global.AdelicEisensteinCuspidalTestStandardizationProof
import Langlands.Global.LocalWavePacketTargetConjugation
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicTemperedVanishingReduction

/-! # Standardizing an inducing parabolic for a fixed compact and standard family -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
  (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Points" => AdelicGroupPoints F G
local notation "Fun" => Points → ℂ
local notation "Param[" H "]" => ComplexCharacterParameter F H
local notation "RealParam[" H "]" => RealCharacterParameter F H

set_option maxHeartbeats 2200000 in
/-- Standardize the source parabolic by rational conjugation while keeping the ambient
compact and the chosen standard family. The source coordinates are transported linearly
and the original continuation is a scalar multiple of the new one. -/
def EisensteinFixedCompactStandardizationStatement : Prop :=
  haveI : LocallyOfFiniteType P.X.hom :=
    IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
  LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsIwasawaCompact (fam.p fam.bot) K →
  ∀ (φ : Fun), IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
  ∀ (E : Param[P] → Fun) (D : Set Param[P]),
    Set.range (imaginaryParameter F P) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
  ∃ (I : StandardIndex F G fam.i fam.ν) (hKI : IsIwasawaCompact (fam.p I) K)
    (eC : Param[P] ≃ₗ[ℂ] Param[fam.P I]) (eR : RealParam[P] ≃ₗ[ℝ] RealParam[fam.P I])
    (φ' : Fun) (E' : Param[fam.P I] → Fun) (D' : Set Param[fam.P I]) (c : Param[P] → ℂ),
    IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I) φ' ∧
    (∀ x, eC (imaginaryParameter F P x) = imaginaryParameter F (fam.P I) (eR x)) ∧
    Set.range (imaginaryParameter F (fam.P I)) ⊆ D' ∧
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E' lam g) D') ∧
    (∀ (m : ℕ) (e : (Fin m → ℝ) ≃ₗ[ℝ] RealParam[P]),
      ContDiff ℝ (⊤ : ℕ∞) (fun x => c (imaginaryParameter F P (e x)))) ∧
    (∀ (x : RealParam[P]), ‖c (imaginaryParameter F P x)‖ = 1) ∧
    (∀ lam, E lam = c lam • E' (eC lam)) ∧
    ∀ [Mono fam.i.hom.hom.left] [Fintype (relativeWeylGroup fam.i)]
      [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left],
      let r' : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I) :=
        ⟨⟨fam.T, fam.i, fam.ν, I.val, fam.f I⟩, fam.isCompatible I⟩
      let hA' := (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
      let hT' := fam.maximalSplit.isSplitSubtorus.1
      ∃ R, ∀ lam, r'.IsRegularParameter hA' hT' R lam → E' lam = hKI.eisensteinSeries φ' lam

set_option maxHeartbeats 5200000 in
theorem eisensteinFixedCompactStandardization :
    EisensteinFixedCompactStandardizationStatement p iU l a r hA hT fam hK rho hsmooth hcalc := by
  intro hU hbot φ hφ E D hD hE hreg
  have hG := fam.connectedReductive
  have hp := r.isCompatible.parabolic
  have hl := r.isCompatible.levi
  obtain ⟨I, s, jP, jM, hpI, hlI, huI⟩ := fam.exists_standardConjugate p iU l hp hU hl
  let t := innerAdelicPoint F G s
  let p' := p ≫ (G.innerIso s).hom
  let hKI := fam.isIwasawaCompact_of_minimal hbot I
  have hpI' : jP.hom ≫ p' = fam.p I := hpI
  have hpInv : jP.inv ≫ fam.p I = p' := by rw [← hpI', Iso.inv_hom_id_assoc]
  have hpRange : SubgroupFunctor.range (fam.p I) = SubgroupFunctor.range p' :=
    le_antisymm (SubgroupFunctor.range_le_of_factor jP.hom hpI')
      (SubgroupFunctor.range_le_of_factor jP.inv hpInv)
  have hMcomp : jM.hom ≫ l ≫ p' = fam.l I ≫ fam.p I := by
    rw [reassoc_of% hlI, hpI']
  have hMInv : jM.inv ≫ fam.l I ≫ fam.p I = l ≫ p' := by rw [← hMcomp, Iso.inv_hom_id_assoc]
  have hMRange : SubgroupFunctor.range (fam.l I ≫ fam.p I) = SubgroupFunctor.range (l ≫ p') :=
    le_antisymm (SubgroupFunctor.range_le_of_factor jM.hom hMcomp)
      (SubgroupFunctor.range_le_of_factor jM.inv hMInv)
  let hK' := hKI.of_range_eq hpRange
  let φ' : Fun := fun g => φ (t⁻¹ * g)
  let : LocallyOfFiniteType P.X.hom :=
    IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
  let : IsAffineHom U.X.hom := hU.1.isClosedSubgroup.isAffineHom
  let : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  have hcmap (q : AdelicGroupPoints F P) :
      map F P G p' q = t * map F P G p q * t⁻¹ := by
    change map F P G (p ≫ (G.innerIso s).hom) q = _
    rw [map_comp_apply_of_hom]
    exact affinePointsTarget_innerIso_hom F G s _
  have hφ'c := IsSquareIntegrableInducedForm.of_conjugate_map r hU hG hK hK' hcmap hφ
  have hφ' : IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth hcalc
      (fam.p I) (fam.iU I) (fam.l I) φ' :=
    IsSquareIntegrableInducedForm.of_iso jP hpI' jM hlI hKI.isCompact huI.symm hφ'c
  let eC := parameterRestrictIsoEquiv jP
  let eR := realParameterRestrictIsoEquiv (F := F) jP
  have heC (lam : Param[P]) : eC lam = parameterRestrict jP.hom lam := rfl
  have himag (x : RealParam[P]) :
      eC (imaginaryParameter F P x) = imaginaryParameter F (fam.P I) (eR x) :=
    parameterRestrict_imaginaryParameter jP.hom x
  let : IsClosedImmersion p'.hom.hom.left := hp.isClosedSubgroup.comp_iso (G.innerIso s)
  let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
  let D' := eC.symm ⁻¹' D
  let E' (mu : Param[fam.P I]) (g : Points) := hK'.heightPower (eC.symm mu) t * E (eC.symm mu) g
  let c (lam : Param[P]) := hK'.heightPower (-lam) t
  refine ⟨I, hKI, eC, eR, φ', E', D', c, hφ', himag, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := eR.surjective y
    change eC.symm (imaginaryParameter F (fam.P I) (eR x)) ∈ D
    rw [← himag, eC.symm_apply_apply]
    exact hD ⟨x, rfl⟩
  · intro g
    have hMero := UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
      (c := fun lam => hK'.heightPower lam t)
      (fun _ chart =>
        (((complexParameterPairing F P).flip (hK'.height t)).comp chart.toLinearMap).toContinuousLinearMap.differentiable.cexp)
      (hE g)
    exact hMero.comp_linearEquiv eC.symm
  · intro m e
    let L := (((complexParameterPairing F P).flip (hK'.height t)).restrictScalars ℝ).comp
      ((imaginaryParameter F P).comp e.toLinearMap)
    have hL : ContDiff ℝ (⊤ : ℕ∞) L := L.toContinuousLinearMap.contDiff
    simpa only [L, c, IsIwasawaCompact.heightPower, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.flip_apply, LinearEquiv.coe_coe, map_neg, LinearMap.neg_apply] using hL.neg.cexp
  · intro x
    dsimp only [c, IsIwasawaCompact.heightPower]
    rw [Complex.norm_exp, complexParameterPairing_re, map_neg, parameterRealPart_imaginaryParameter,
      neg_zero, map_zero, LinearMap.zero_apply, Real.exp_zero]
  · intro lam
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, E', eC.symm_apply_apply, c, ← mul_assoc,
      IsIwasawaCompact.heightPower, map_neg, LinearMap.neg_apply, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  · intro _ _ _ r' hA' hT'
    let r₀ := r.compAmbientIso (G.innerIso s)
    let : IsIso (G.innerIso s).hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (G.innerIso s))).hom)
    let : Mono r₀.data.i.hom.hom.left :=
      inferInstanceAs (Mono (r.data.i.hom.hom.left ≫ (G.innerIso s).hom.hom.hom.left))
    let : Fintype (relativeWeylGroup r₀.data.i) :=
      @Fintype.ofFinite _ (hG.finite_relativeWeylGroup _ r₀.isCompatible.maximalSplit)
    let : Mono (CommGroupScheme.groupHom r₀.data.f).hom.hom.left :=
      inferInstanceAs (Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left)
    obtain ⟨R, hR⟩ := hreg
    obtain ⟨S, hS⟩ := rootPresentationRegularityComparison F G P M (fam.P I) (fam.M I) A (fam.A I)
      p' l a r₀ (fam.p I) (fam.l I) (fam.a I) r' hA hT hA' hT' hG jP.hom hpI'
      hpRange.symm hMRange.symm R
    refine ⟨S, fun mu hmu => ?_⟩
    obtain ⟨lam, rfl⟩ := eC.surjective mu
    have hreg₀ : r₀.IsRegularParameter hA hT R lam := hS lam (heC lam ▸ hmu)
    have hregOrig := (eisensteinRegularityAmbientTransport F G G P M A p l a r (G.innerIso s)
      hA hT R lam).mp hreg₀
    funext g
    have hs := hK.eisensteinSeries_conjugate_parabolic s hK' hl hU hφ.1.1 lam g
    have heq := hK'.eisensteinSeries_eq_of_range_eq hKI jP.hom hpI' hpRange.symm φ' lam g
    dsimp only [E']
    rw [eC.symm_apply_apply, hR lam hregOrig, heC]
    exact hs.symm.trans heq

end Langlands.Global
