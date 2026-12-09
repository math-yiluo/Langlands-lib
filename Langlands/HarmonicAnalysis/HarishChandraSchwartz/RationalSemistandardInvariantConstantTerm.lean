import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInvariance
import Langlands.Representation.Plancherel.ProductInducedOrbitLeviCoefficient

/-! # Weyl comparison terms of an invariant family as orbit Levi coefficients -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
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

variable (a ha mu d) in
/-- The Levi coefficient `c_v(ω)(g)(m)` of a smooth section `v` of a full index `t` at a point
`ω` of the orbit of `t`, read at any representative of `ω`. -/
abbrev orbitLeviCoefficient (t : Theta) (v : Sections t) (ω : Orbit t)
    (g : rationalPoints G × rationalPoints G) (m : levi t.1) : ℂ :=
  unitaryOrbitLeviCoefficient (decomposition t.1) (isClosed_radical t.1)
    (chosenLeviModel t.1).normCharacters (base a ha mu t)
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    v.val ω g m

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- At an actual representative, the orbit Levi coefficient of a smooth section is the
ordinary Levi coefficient of its value. -/
theorem orbitLeviCoefficient_representative (t : Theta) (v : Sections t)
    (A : Representatives a ha mu t) (g : rationalPoints G × rationalPoints G) (m : levi t.1) :
    orbitLeviCoefficient a ha mu d t v (orbitPoint t A) g m = leviCoefficientAt A.val (v.val A) g m :=
  unitaryOrbitLeviCoefficient_representative (decomposition t.1) (isClosed_radical t.1)
    (chosenLeviModel t.1).normCharacters (base a ha mu t)
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    v.val v.property.1 A g m

variable (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  {t : Theta} {q : SemistandardSpectralIndex i} (n : C.Lift t q)

/-- **Weyl comparison terms of a pair of related sections.** If the section `w` of the target
`t_n` of a compact Weyl lift `n` is the normalized comparison of the section `v` of `t` at every
representative, then the comparison term of `v` at an orbit point `ω` of `t` is the orbit Levi
coefficient of `w` at the transported point. -/
theorem constantTermWeylOrbit_eq_orbitLeviCoefficient (v : Sections t)
    (w : Sections (C.target t q n))
    (hw : ∀ A : Representatives a ha mu t,
      w.val (C.representative t q n A) = C.fiberComparison t q n A (v.val A))
    (ω : Orbit t) (g : rationalPoints G × rationalPoints G) (m : levi q) :
    constantTermWeylOrbit C n v ω g m =
      orbitLeviCoefficient a ha mu d (C.target t q n) w
        (WeylSectionComparisonData.orbitPointComparison t C q n ω) g m := by
  obtain ⟨A, rfl⟩ := GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω
  rw [constantTermWeylOrbit_representative, WeylSectionComparisonData.orbitPointComparison_representative]
  refine Eq.trans ?_ (orbitLeviCoefficient_representative (C.target t q n) w
    (C.representative t q n A) g m).symm
  unfold constantTermWeylFiber
  rw [hw A]
  rfl

/-- The comparison terms of an invariant family are orbit Levi coefficients of the family at
the target index. -/
theorem constantTermWeylOrbit_component_of_isWeylInvariant
    (f : rationalSemistandardThetaSmoothSections.{u, uV} a ha mu d) (hf : IsWeylInvariant C f.val)
    (ω : Orbit t) (g : rationalPoints G × rationalPoints G) (m : levi q) :
    constantTermWeylOrbit C n (rationalSemistandardThetaComponent a ha mu d t f) ω g m =
      orbitLeviCoefficient a ha mu d (C.target t q n)
        (rationalSemistandardThetaComponent a ha mu d (C.target t q n) f)
        (WeylSectionComparisonData.orbitPointComparison t C q n ω) g m :=
  constantTermWeylOrbit_eq_orbitLeviCoefficient C n _ _ (fun A => hf t q n A) ω g m

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)

/-- **Change of variables on the orbit.** Under the hypothesis of
`constantTermWeylOrbit_eq_orbitLeviCoefficient`, integrability of the comparison terms over the
orbit of `t` is integrability of the orbit Levi coefficients of `w` over the orbit of the target,
and the two integrals agree. -/
theorem integral_constantTermWeylOrbit_eq (v : Sections t) (w : Sections (C.target t q n))
    (hw : ∀ A : Representatives a ha mu t,
      w.val (C.representative t q n A) = C.fiberComparison t q n A (v.val A))
    (g : rationalPoints G × rationalPoints G) (m : levi q) :
    (Integrable (fun ω => constantTermWeylOrbit C n v ω g m)
        (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t) ↔
      Integrable (fun ω => orbitLeviCoefficient a ha mu d (C.target t q n) w ω g m)
        (GlobalSynthesis.componentOrbitMeasure a ha mu hindex (C.target t q n))) ∧
    ∫ ω, constantTermWeylOrbit C n v ω g m
        ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t =
      ∫ ω, orbitLeviCoefficient a ha mu d (C.target t q n) w ω g m
        ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex (C.target t q n) := by
  have hmp := WeylSectionComparisonData.orbitPointComparison_measurePreserving t C q n hindex
  have he := (WeylSectionComparisonData.orbitPointComparison t C q n).measurableEmbedding
  have hfun : (fun ω => constantTermWeylOrbit C n v ω g m) =
      (fun ω' => orbitLeviCoefficient a ha mu d (C.target t q n) w ω' g m) ∘
        WeylSectionComparisonData.orbitPointComparison t C q n :=
    funext fun ω => constantTermWeylOrbit_eq_orbitLeviCoefficient C n v w hw ω g m
  rw [hfun]
  exact ⟨hmp.integrable_comp_emb he,
    hmp.integral_comp he (fun ω' => orbitLeviCoefficient a ha mu d (C.target t q n) w ω' g m)⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
