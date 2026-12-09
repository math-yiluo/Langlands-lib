import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardNestedFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.InducedCoefficientTwistXi
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardRadicalConvergence

/-! # Orbit integrability of the common-Levi Weyl terms -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean SourceMeasure.modelAffineHom
  SourceMeasure.modelAffine SourceMeasure.modelTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Orbit" => GlobalForm.OrbitPoint a ha mu
set_option hygiene false in
local notation "orbitPoint" => GlobalSynthesis.componentOrbitPoint a ha mu

section EvaluatedSection

variable {t : Theta} (s : Sections t) (g : rationalPoints G × rationalPoints G) (m : levi t.1)

set_option hygiene false in
local notation "model" => chosenLeviModel t.1
set_option hygiene false in
local notation "π" => base a ha mu t
set_option hygiene false in
local notation "e" => (model).unitaryCoordinates.toMulEquiv
set_option hygiene false in
local notation "ν" => (model).normCharacters
set_option hygiene false in
local notation "h" => decomposition t.1
set_option hygiene false in
local notation "hU" => isClosed_radical t.1
set_option hygiene false in
local notation "hP" => isClosed_parabolic t.1
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "dk" => d t.1
set_option hygiene false in
local notation "param" => unitaryOrbitParameterRepresentative ν π e
set_option hygiene false in
local notation "torusRes" => productInducedFamilyRestriction ν e h K hP (dk).isCompact
  (model).continuous_normCharacters (dk).projection_continuous hU (dk).factorization (π).obj
set_option hygiene false in
local notation "pullback" => productInducedOrbitPullback ν π e h hU
set_option hygiene false in
local notation "translated" => productInducedOrbitRepresentation h hU ν π g s.val
set_option hygiene false in
local notation "evalAtOne" => (1 : (K).prod K)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating an actual smooth product section and taking its Levi coefficient
is smooth along the finite torus of actual twists. -/
theorem smooth_leviCoefficientAt_parameter :
    IsSmoothFiniteTorusFunction (fun z => leviCoefficientAt (param z).val (s.val (param z)) g m) := by
  let L : CoefficientTensor (π).obj →ₗ[ℂ] ℂ :=
    (LocallyConstant.evalₗ ℂ m).comp (coefficientTensorMap (π).obj)
  have hfinite := productInducedOrbitRepresentation_full_evaluation_mem h hU ν π K hP (dk).isCompact
    (model).continuous_normCharacters (dk).projection_continuous (dk).factorization e
    (model).unitaryCoordinates_hasLaurent g s evalAtOne
  have hlin := mem_finiteSmoothFamilies_linearMap hfinite L
  have hsm := mem_finiteSmoothFamilies_smul hlin
    (unitaryUnramifiedSmoothEvaluation ν e (model).unitaryCoordinates_hasLaurent m)
  have heq : (fun z => leviCoefficientAt (param z).val (s.val (param z)) g m) =
      (fun z => (((e).symm z).val m : ℂ) *
        L (productInducedCompactEvaluation h K (π).obj (torusRes (pullback translated) z) evalAtOne)) := by
    funext z
    let χ := unitaryTorusParameter ν e z
    have hev := productInducedCompactEquiv_eval ν h K hP (dk).isCompact
      (model).continuous_normCharacters (dk).projection_continuous hU (dk).factorization χ (π).obj
      (translated (param z)) evalAtOne
    change productInducedCompactEvaluation h K (π).obj (torusRes (pullback translated) z) evalAtOne =
      productCompactTwistTensorEquiv ν χ (π).obj
        (semistandardCoefficientEval (s.val (param z)) ((1 : rationalPoints G × rationalPoints G) * g))
      at hev
    have hc := coefficientTensorMap_twist ν χ (π).obj
      (semistandardCoefficientEval (s.val (param z)) g) m
    change leviCoefficientAt (param z).val (s.val (param z)) g m = _ at hc
    exact hc.trans (congrArg (fun v : CoefficientTensor (π).obj => (((e).symm z).val m : ℂ) * L v)
      (show productCompactTwistTensorEquiv ν χ (π).obj (semistandardCoefficientEval (s.val (param z)) g) =
        productInducedCompactEvaluation h K (π).obj (torusRes (pullback translated) z) evalAtOne from by
        simpa only [one_mul] using hev.symm))
  obtain ⟨k, c, b, hsum⟩ := (mem_finiteSmoothFamilies_iff _ ℂ _).mp hsm
  have hsum' : (fun z => (((e).symm z).val m : ℂ) *
        L (productInducedCompactEvaluation h K (π).obj (torusRes (pullback translated) z) evalAtOne)) =
      (fun z => ∑ j, (c j).val z * b j) := by
    funext z
    simpa only [smul_eq_mul, unitaryUnramifiedSmoothEvaluation_apply] using hsum z
  rw [heq, hsum']
  change ContDiff ℝ ∞ (fun θ => ∑ j, (c j).val (finiteTorusExp θ) * b j)
  exact ContDiff.sum fun j _ =>
    (show ContDiff ℝ ∞ (fun θ => (c j).val (finiteTorusExp θ)) from (c j).property).mul contDiff_const

/-- A scalar on the orbit with these values on all actual representatives is continuous. -/
theorem continuous_of_leviCoefficientAt (f : Orbit t → ℂ)
    (hf : ∀ A : Representatives a ha mu t, f (orbitPoint t A) = leviCoefficientAt A.val (s.val A) g m) :
    Continuous f := by
  let C := (model).splitCenter (a t.1)
  let hC := (model).splitCenter_le_center (a t.1) (ha t.1)
  let OBase := WeylSectionComparisonData.discreteSeriesBase t
  apply (isOpenQuotientMap_discreteSeriesOrbitMap C hC (mu t.1) ν OBase).isQuotientMap.continuous_iff.mpr
  have hcont := (smooth_leviCoefficientAt_parameter s g m).continuous.comp (model).unitaryCoordinates.continuous
  refine hcont.congr ?_
  intro χ
  exact Eq.trans (congrArg (fun z => leviCoefficientAt (param z).val (s.val (param z)) g m)
    (show (model).unitaryCoordinates χ = e χ from rfl)) (by
    rw [← hf]
    simp only [Function.comp_apply]
    exact congrArg f (show orbitPoint t (param (e χ)) =
      discreteSeriesOrbitMap C hC (mu t.1) ν OBase χ from by
      change discreteSeriesOrbitMap C hC (mu t.1) ν OBase ((e).symm (e χ)) = _
      rw [(e).symm_apply_apply]))

end EvaluatedSection

section WeylTerm

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (v : Sections t) (g : rationalPoints G × rationalPoints G) (m : levi q)

/-- The actual normalized comparison has a continuous evaluated coefficient on the source orbit. -/
theorem continuous_constantTermWeylOrbit :
    Continuous (fun omega => constantTermWeylOrbit C n v omega g m) := by
  let eO := WeylSectionComparisonData.orbitPointComparison t C q n
  let target := C.target t q n
  let s := C.smoothComparison t q n v
  let f : Orbit target → ℂ := fun omega => constantTermWeylOrbit C n v (eO.symm omega) g m
  have hf : Continuous f := by
    apply continuous_of_leviCoefficientAt s g m
    intro B
    obtain ⟨A, hA⟩ := GlobalSynthesis.componentOrbitPoint_surjective a ha mu t
      (eO.symm (orbitPoint target B))
    let B' := C.representative t q n A
    have hpoint : orbitPoint target B' = orbitPoint target B := by
      refine (WeylSectionComparisonData.orbitPointComparison_representative t C q n A).symm.trans ?_
      exact (congrArg eO hA).trans (eO.apply_symm_apply _)
    have hclass :
        (Quotient.mk _ B'.val : SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi q)) =
          Quotient.mk _ B.val := congrArg (fun omega => omega.val.val) hpoint
    let iso := SmoothRep.equivOfIso
      ((irreducibleAdmissibleProperty (k := ℂ) (G := levi q)).ι.mapIso
        (Classical.choice (Quotient.exact hclass)))
    calc
      f (orbitPoint target B) = constantTermWeylFiber C n v A g m :=
        (congrArg (fun omega => constantTermWeylOrbit C n v omega g m) hA.symm).trans
          (constantTermWeylOrbit_representative C n v A g m)
      _ = leviCoefficientAt B'.val (s.val B') g m := by
        exact congrArg (fun x : WeylSections.orbitFiber B'.val => leviCoefficientAt B'.val x g m)
          (C.smoothComparison_apply t q n v A).symm
      _ = leviCoefficientAt B.val (s.val B) g m := by
        rw [s.property.1 B' B iso]
        exact (leviCoefficientAt_transport iso (s.val B') g m).symm
  exact (hf.comp eO.continuous).congr (fun omega =>
    congrArg (fun x => constantTermWeylOrbit C n v x g m) (eO.symm_apply_apply omega))

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)

/-- Each summand in the common-Levi formula is integrable for the actual orbit measure. -/
theorem integrable_constantTermWeylOrbit :
    Integrable (fun omega => constantTermWeylOrbit C n v omega g m)
      (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t) := by
  let model := chosenLeviModel t.1
  let : CompactSpace (unitaryUnramifiedCharacters model.normCharacters) :=
    model.unitaryCoordinates.symm.toHomeomorph.compactSpace
  let : CompactSpace (Orbit t) := compactSpace_discreteSeriesOrbit
    (model.splitCenter (a t.1)) (model.splitCenter_le_center (a t.1) (ha t.1))
    (mu t.1) model.normCharacters (WeylSectionComparisonData.discreteSeriesBase t)
  exact (continuous_constantTermWeylOrbit C n v g m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end WeylTerm

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
