import Langlands.Shimura.PEL.HarrisKottwitzUniformizerLefschetzTrace
import Langlands.Geometry.EtaleSmoothProperPurity

/-! # Frobenius on the cohomology of positive uniformizer reductions -/

noncomputable section

universe wX wA wX' wO

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open NumberField IsDedekindDomain Langlands.Global AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.PowerReductionRefinement Langlands.Shimura.Coefficients
open Langlands.Geometry EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open EtaleFrobeniusCorrespondenceLefschetz EtaleSmoothProperPurity HarrisKottwitz

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable (v : Global.FinitePlace F) {X : Scheme.{0}}
variable (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
variable {p : Global.FinitePlace ℚ} (l : FinitePlacesAbove K p)
variable (π : CoefficientIntegers l.1)

set_option hygiene false in
local notation "A" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "O" => CoefficientIntegers l.1
set_option hygiene false in
local notation "Xs" => placeGeometricSpecialFibre v f
set_option hygiene false in
local notation "X₀" => placeClosedFibre v f
set_option hygiene false in
local notation "pr" => placeGeometricSpecialToClosedFibre v f
set_option hygiene false in
local notation "f₀" => placeClosedFibreStructure v f
set_option hygiene false in
local notation "I[" g "]" => inverseImage g A
set_option hygiene false in
local notation "J[" g "]" => inverseImage g O
set_option hygiene false in
local notation "res[" j "]" => placeGeometricSpecialMap v f (geometricFrobeniusLift v ^ j)
set_option hygiene false in
local notation "rel[" j "]" => placeGeometricSpecialFrobenius v f j
set_option hygiene false in
local notation "Ext" => ModuleCat.extendScalars
  (Pi.evalRingHom (fun t : FinitePlacesAbove K p => CoefficientIntegers t.1) l)

variable (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ A)
variable [HasDerivedCategory.{wX} (ModuleSheaf Xs A)] [HasDerivedCategory.{wA} (ModuleCat.{0} A)]
variable [HasDerivedCategory.{wX'} (ModuleSheaf Xs O)] [HasDerivedCategory.{wO} (ModuleCat.{0} O)]

set_option hygiene false in
local notation "Lg" => L ⋙ I[pr]
set_option hygiene false in
local notation "Lπ" => cmHarrisUniformizerReduction l π L
set_option hygiene false in
local notation "Sπ" => Lπ ⋙ J[pr]
set_option hygiene false in
local notation "Ug" => cmHarrisUniformizerReduction l π Lg

/-- On cohomology of a geometric special fibre, the Frobenius of the positive
uniformizer reductions corresponds to projection of the original Frobenius
to the chosen coefficient place. -/
theorem cmHarrisUniformizerCohomologyFrobenius_intertwines
    {m e : ℕ} (he : 0 < e) (hπ : Associated (m : O) (π ^ e))
    (hL : IsPowerCokernelSystem (m : A) Lg id) (q j : ℕ) :
    let φ := (Functor.associator L I[pr] I[rel[j]]).hom ≫ Functor.whiskerLeft L
      (frobeniusCoefficient (𝒪 := A) f₀ pr rel[j] j (placeGeometricSpecialFrobenius_closed v f j))
    let φπ := cmHarrisUniformizerLefschetzCoefficient v f l (π := π) L j
    ∃ eH : (Ext).obj (limit (Lg ⋙ cohomology Xs A q)) ≅ limit (Sπ ⋙ cohomology Xs O q),
      (Ext).map (limMap (frobeniusOperator q φ)) ≫ eH.hom =
        eH.hom ≫ limMap (frobeniusOperator q φπ) := by
  dsimp only
  let eU := cmHarrisUniformizerInverseImageIso l pr π L
  let φr := cmHarrisResidueFrobeniusCoefficient v f L j
  let φu := cmHarrisUniformizerPullbackCoefficient l res[j] π φr
  let φb := cmHarrisUniformizerLefschetzCoefficient v f l (π := π) L j
  let T := frobeniusOperator q φr
  let Tu := frobeniusOperator q φu
  let Tb := frobeniusOperator q φb
  have hT : frobeniusOperator q ((Functor.associator L I[pr] I[rel[j]]).hom ≫
      Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := A) f₀ pr rel[j] j
        (placeGeometricSpecialFrobenius_closed v f j))) = T := by
    apply NatTrans.ext
    funext r
    change cohomologyPullbackWithCoefficients rel[j] A q
      (((Functor.associator L I[pr] I[rel[j]]).hom ≫ Functor.whiskerLeft L
        (frobeniusCoefficient (𝒪 := A) f₀ pr rel[j] j
          (placeGeometricSpecialFrobenius_closed v f j))).app r) =
      cohomologyPullbackWithCoefficients res[j] A q (φr.app r)
    simp only [φr, cmHarrisResidueFrobeniusCoefficient, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp]
    exact cohomologyPullbackWithCoefficients_placeLefschetzFrobenius v f (L.obj r) q j
  have hstage (r : ℕᵒᵖ) :
      (Ext).map (T.app (op (r.unop + 1))) ≫ cmHarrisUniformizerCohomologyStageMap l π Lg q r =
        cmHarrisUniformizerCohomologyStageMap l π Lg q r ≫ Tu.app r :=
    cmHarrisUniformizerCohomologyStageMap_pullback l res[j] π φr r q
  let eA := cmHarrisUniformizerCohomologyLimitIso l Lg he hπ hL q
  have hA := cmHarrisUniformizerCohomologyLimitIso_intertwines l Lg he hπ hL q T Tu hstage
  let eB := Functor.isoWhiskerRight eU (cohomology Xs O q)
  have hB : Tb ≫ eB.hom = eB.hom ≫ Tu := by
    apply NatTrans.ext
    funext r
    change cohomologyPullbackWithCoefficients rel[j] O q (φb.app r) ≫
        (cohomology Xs O q).map (eU.hom.app r) =
      (cohomology Xs O q).map (eU.hom.app r) ≫
        cohomologyPullbackWithCoefficients res[j] O q (φu.app r)
    have hb : φb.app r =
        (frobeniusCoefficient (𝒪 := O) f₀ pr rel[j] j
          (placeGeometricSpecialFrobenius_closed v f j)).app ((Lπ).obj r) := by
      simp only [φb, cmHarrisUniformizerLefschetzCoefficient, NatTrans.comp_app,
        Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp]
    rw [hb, cohomologyPullbackWithCoefficients_placeLefschetzFrobenius]
    simp only [modelCohomologyPullback, cohomologyPullbackWithCoefficients, Category.assoc]
    rw [cohomologyPullback_naturality_assoc, ← (cohomology Xs O q).map_comp,
      ← (cohomology Xs O q).map_comp]
    exact congrArg (fun t => (cohomologyPullback res[j] O q).app _ ≫ (cohomology Xs O q).map t)
      (cmHarrisUniformizerPullbackCoefficient_over l π pr res[j]
        (placeGeometricSpecialMap_closed v f (geometricFrobeniusLift v ^ j)) L r).symm
  let eBlim := lim.mapIso eB
  have hBlim : limMap Tb ≫ eBlim.hom = eBlim.hom ≫ limMap Tu := by
    change lim.map Tb ≫ lim.map eB.hom = lim.map eB.hom ≫ lim.map Tu
    rw [← Functor.map_comp, ← Functor.map_comp, hB]
  refine ⟨eA ≪≫ eBlim.symm, ?_⟩
  rw [hT]
  change (Ext).map (limMap T) ≫ eA.hom ≫ eBlim.inv = (eA.hom ≫ eBlim.inv) ≫ limMap Tb
  apply (cancel_mono eBlim.hom).mp
  simp only [Category.assoc, hBlim, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact hA

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
