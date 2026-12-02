import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

/-! # Root factors for the regularized weak intertwining terms -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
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

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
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

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "Orbit" => GlobalForm.OrbitPoint a ha mu

/-- Waldspurger VI.4.1(ii), pp. 312–313. Near each orbit point there are common
root exponents for the component density and both opposite-pair operators. The
regularizing shift gives jointly continuous factors with a uniform ratio bound,
and the pole-cleared intertwining terms extend continuously to parameter zero. -/
def CommonLeviRegularizedWeakPoleDataStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i),
    q.levi = t.1.levi → LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t) →
    letI := hG.finite_relativeWeylGroup i hi
    let W := SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)
    ∀ (lift : W → C.Lift t q),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      ∀ (v : Sections t) (m : levi q) (ω₀ : Orbit t),
        ∃ N₀ ∈ 𝓝 ω₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∃ (r : ℕ) (e : Fin r → ℕ) (B : ℝ) (ℓ : Fin r → Orbit t → ℂ)
            (f : W → Fin r → Orbit t → ℝ → ℂ) (h : Orbit t → ℂ)
            (g : W → Orbit t → ℝ → ℂ),
            (∀ w j, ContinuousOn (fun x : Orbit t × ℝ => f w j x.1 x.2)
              (N₀ ×ˢ Set.Ico 0 ε₀)) ∧
            (∀ w j, ∀ ω ∈ N₀, f w j ω 0 = ℓ j ω) ∧
            (∀ w j, ∀ ω ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ℓ j ω‖ ≤ B * ‖f w j ω ε‖) ∧
            ContinuousOn h N₀ ∧
            (∀ w, ContinuousOn (fun x : Orbit t × ℝ => g w x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀)) ∧
            (∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t, ω ∈ N₀ →
              (∀ j, ℓ j ω ≠ 0) ∧
              GlobalForm.componentDensity hG a ha mu C.presentation Q t ω =
                h ω * (∏ j, ℓ j ω ^ (2 * e j)) ∧
              ∀ ε ∈ Set.Ioo 0 ε₀, ∀ w,
                g w ω ε = (∏ j, (ℓ j ω * f w j ω ε) ^ e j) *
                  commonLeviRegularizedWeakIntertwiningTerm C hi (lift w) v m ω ε)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
