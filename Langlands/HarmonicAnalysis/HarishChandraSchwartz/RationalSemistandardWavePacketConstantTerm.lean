import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardComparisonOrbitMeasure
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalSemistandardComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionTargets

/-! # The common-Levi constant term of an actual semistandard wave packet -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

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
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

/-- The ordinary Levi coefficient of the value of an actual product-induced section. -/
def leviCoefficientAt {q : SemistandardSpectralIndex i}
    (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi q))
    (v : orbitFiber A) (g : rationalPoints G × rationalPoints G) (m : levi q) : ℂ :=
  coefficientTensorMap A.obj
    (Induction.eval ((parabolic q).prod (parabolic q))
      (inducingRepresentation ((decomposition q).prod (decomposition q))
        ((isClosed_radical q).prod (isClosed_radical q))
        (productLeviObject A.obj A.obj.contragredient)) v g) m

/-- The coefficient of the evaluated product section depends only on the inducing isomorphism class. -/
theorem leviCoefficientAt_transport {q : SemistandardSpectralIndex i}
    {A B : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi q)}
    (e : A.obj.representation.Equiv B.obj.representation)
    (v : orbitFiber A) (g : rationalPoints G × rationalPoints G) (m : levi q) :
    leviCoefficientAt B (productInducedCoefficientTransport (decomposition q)
      (isClosed_radical q) e v) g m = leviCoefficientAt A v g m := by
  have heval := productInducedCoefficientTransport_eval (decomposition q) (isClosed_radical q) e v g
  exact (congrArg (fun t : CoefficientTensor B.obj => coefficientTensorMap B.obj t m) heval).trans
    (congrArg (fun f : LocallyConstant (levi q) ℂ => f m) (coefficientTensorMap_congr e _))

variable {hG : IsConnectedReductive G}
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
set_option hygiene false in
local notation "orbitPoint" => GlobalSynthesis.componentOrbitPoint a ha mu

variable {t : Theta} {q : SemistandardSpectralIndex i} (n : C.Lift t q)

set_option hygiene false in
local notation "comparison" => C.fiberComparison t q n

/-- Evaluate the actual normalized Weyl comparison on an inducing representative. -/
def constantTermWeylFiber (v : Sections t) (A : Representatives a ha mu t)
    (g : rationalPoints G × rationalPoints G) (m : levi q) : ℂ :=
  leviCoefficientAt (conjugateBase (C.centralizer_le t.1) (d t.1).compact n A.val)
    (comparison A (v.val A)) g m

/-- Coherent sections and natural comparison give the same scalar on equivalent representatives. -/
theorem constantTermWeylFiber_eq_of_orbitPoint_eq (v : Sections t)
    {A B : Representatives a ha mu t} (h : orbitPoint t A = orbitPoint t B)
    (g : rationalPoints G × rationalPoints G) (m : levi q) :
    constantTermWeylFiber C n v A g m = constantTermWeylFiber C n v B g m := by
  have hclass : (Quotient.mk _ A.val : SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi t.1)) =
      Quotient.mk _ B.val := congrArg (fun ω => ω.val.val) h
  let e := SmoothRep.equivOfIso
    ((irreducibleAdmissibleProperty (k := ℂ) (G := levi t.1)).ι.mapIso
      (Classical.choice (Quotient.exact hclass)))
  have hcompare := C.fiberComparison_natural t q n A B e (v.val A)
  rw [← v.property.1 A B e] at hcompare
  unfold constantTermWeylFiber
  rw [hcompare]
  exact (leviCoefficientAt_transport
    (conjugateInducingEquiv (chosenLeviModel t.1) (d t.1) (C.centralizer_le t.1) n
      (base a ha mu t) e) (comparison A (v.val A)) g m).symm

/-- The evaluated normalized comparison on the unitary discrete-series orbit. -/
def constantTermWeylOrbit (v : Sections t) (ω : Orbit t)
    (g : rationalPoints G × rationalPoints G) (m : levi q) : ℂ :=
  constantTermWeylFiber C n v
    (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)) g m

/-- The orbit coefficient at any actual representative is its own normalized comparison. -/
theorem constantTermWeylOrbit_representative (v : Sections t) (A : Representatives a ha mu t)
    (g : rationalPoints G × rationalPoints G) (m : levi q) :
    constantTermWeylOrbit C n v (orbitPoint t A) g m = constantTermWeylFiber C n v A g m :=
  constantTermWeylFiber_eq_of_orbitPoint_eq C n v
    (Classical.choose_spec (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t (orbitPoint t A))) g m

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- Waldspurger VI.4.1(ii) on the literal common Levi, with the comparison at every compact Weyl lift. -/
def CommonLeviConstantTermStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ∀ (hmem : ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ)
    (t : Theta) (v : Sections t) (q : SemistandardSpectralIndex i),
    q.levi = t.1.levi → LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t) →
    letI := hG.finite_relativeWeylGroup i hi
    let W := SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)
    ∀ (lift : W → C.Lift t q),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      let f := schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t v
      let muU := subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)
      let muO := GlobalSynthesis.componentOrbitMeasure a ha mu hindex t
      ∀ (g : rationalPoints G × rationalPoints G) (m : levi q),
        Integrable (fun u : radical q =>
          f (g.2⁻¹ * ((m : rationalPoints G) * (u : rationalPoints G)) * g.1)) muU ∧
        (∀ w, Integrable (fun ω => constantTermWeylOrbit C (lift w) v ω g m) muO) ∧
        constantTermInd muU (semistandardUnipotentModulus q) f g m =
          sourceWeylScale hG C.presentation hK t.1 •
            ∫ ω, semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
              (fun w => constantTermWeylOrbit C (lift w) v ω g m) ∂muO

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
