import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRadicalAverageProof

/-! # Translation in the common-Levi formula -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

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
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Orbit" => GlobalForm.OrbitPoint a ha mu

variable {t : Theta} {q : SemistandardSpectralIndex i} (n : C.Lift t q)
  (g : rationalPoints G × rationalPoints G) (v : Sections t)

set_option hygiene false in
local notation "act" => SourceForm.smoothAction (chosenLeviModel t.1) (d t.1) (base a ha mu t)

/-- The orbit integrand at a pair of translates is the identity evaluation
of the same comparison on the translated smooth section. -/
theorem constantTermWeylOrbit_translate (omega : Orbit t) (m : levi q) :
    constantTermWeylOrbit C n (act g v) omega 1 m = constantTermWeylOrbit C n v omega g m := by
  obtain ⟨A, rfl⟩ := GlobalSynthesis.componentOrbitPoint_surjective a ha mu t omega
  refine (constantTermWeylOrbit_representative C n (act g v) A 1 m).trans
    (Eq.trans ?_ (constantTermWeylOrbit_representative C n v A g m).symm)
  let transport := C.fiberComparison t q n A
  let B := conjugateBase (C.centralizer_le t.1) (d t.1).compact n A.val
  have hg : transport ((act g v).val A) = (orbitFiber B).representation g (transport (v.val A)) := by
    exact congrArg (fun L => L (v.val A)) (transport.isIntertwining' g)
  change leviCoefficientAt B (transport ((act g v).val A)) 1 m =
    leviCoefficientAt B (transport (v.val A)) g m
  rw [hg]
  have he : leviCoefficientAt B ((orbitFiber B).representation g (transport (v.val A))) 1 m =
      leviCoefficientAt B (transport (v.val A)) ((1 : rationalPoints G × rationalPoints G) * g) m := rfl
  simpa only [one_mul] using he

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d C.presentation hindex Q

variable [Finite (relativeWeylGroup i)]

set_option hygiene false in
local notation "W" => SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)
set_option hygiene false in
local notation "weylSum" => semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)

/-- An identity valid at the pair of identities for every smooth section
extends to every pair of ambient arguments with the same scalar and measures. -/
theorem commonLeviConstantTerm_of_atOne (muU : Measure (radical q)) (scale : ℝ)
    (lift : W → C.Lift t q)
    (hOne : ∀ (s : Sections t) (m : levi q),
      constantTermInd muU (semistandardUnipotentModulus q) (packet t s) 1 m =
        scale • ∫ omega, weylSum (fun w => constantTermWeylOrbit C (lift w) s omega 1 m)
          ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)
    (m : levi q) :
    constantTermInd muU (semistandardUnipotentModulus q) (packet t v) g m =
      scale • ∫ omega, weylSum (fun w => constantTermWeylOrbit C (lift w) v omega g m)
        ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t := by
  have hLeft : constantTermInd muU (semistandardUnipotentModulus q) (packet t (act g v)) 1 m =
      constantTermInd muU (semistandardUnipotentModulus q) (packet t v) g m := by
    have hAct : packet t (act g v) = translate g.1 g.2 (packet t v) :=
      funext fun x => GlobalSynthesis.componentPacket_translate (a := a) (ha := ha) (mu := mu)
        (d := d) (hG := hG) (rs := C.presentation) (hindex := hindex) (Q := Q) t g v x
    rw [hAct, constantTermInd_translate]
    simp only [Prod.fst_one, Prod.snd_one, one_mul, Prod.mk.eta]
  refine hLeft.symm.trans ((hOne (act g v) m).trans (congrArg (scale • ·) ?_))
  refine integral_congr_ae (Filter.Eventually.of_forall fun omega => ?_)
  exact congrArg weylSum (funext fun w => constantTermWeylOrbit_translate C (lift w) g v omega m)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
