import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityInputs

/-! # A uniform bound of the common-Levi weak terms by the spherical function of the Levi

In the proof of Proposition VI.4.1(ii) (printed p. 310), Waldspurger expands the weak constant
term `(E^G_P ψ_ω)^w_{P̄'}` along the opposite parabolic of a parabolic `P'` with the same Levi
`M` as `P` into the terms `e(s, ω, u')`, `s ∈ W(G|M)` (equality (6), from Proposition V.1.1 and
Corollary V.2.3), and bounds `|μ(ω) e(s, ω, u')(x)|` by `c Ξ^M(x)` uniformly in `ω`
(Corollary III.1.2). This module states the resulting uniform bound of the weak terms on the
common Levi (`CommonLeviWeakTermXiBoundStatement`).
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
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

local instance weakXiBoundModelAffine {p : SemistandardSpectralIndex i}
    {K : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (s : SemistandardLeviCompactTrace p K ν) : IsAffineHom s.model.scheme.X.hom :=
  s.model.reductive.isAffineHom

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

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Uniform `Ξ^{M'}` bound of the weak terms on the common Levi** (Waldspurger VI.4.1, proof
of (ii), printed p. 310: equality (6) from Proposition V.1.1 and Corollary V.2.3, and the bound
of its terms by Corollary III.1.2). Under the hypotheses of `CommonLeviConstantTermStatement`,
let `τ` be a unit with `τⁿ → 0`, `t` a component, `q` an index with the same literal Levi `M'`,
and `s` a model of `M'` carrying the trace of `K`, with spherical function
`Ξ^{M'} = s.model.literalXi`. For every section `Y` there is a constant `c` such that
`|μ(ω) (E^G_P Y_ω)^w_{P̄'}(x)| ≤ c Ξ^{M'}(x)` for every orbit point `ω` and every `x ∈ M'`. Here
`μ` is the packet density and `oppositeWeakConstantTerm` is the weak constant term along the
opposite parabolic `P̄' = P(χ⁻¹)` of the presenting cocharacter `χ` of `q`. -/
def CommonLeviWeakTermXiBoundStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i), q.levi = t.1.levi →
    ∀ (s : SemistandardLeviCompactTrace q K ν) (Y : Sections t), ∃ c : ℝ,
      ∀ (ω : GlobalForm.OrbitPoint a ha mu t) (x : levi q),
        ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t ω *
            oppositeWeakConstantTerm (C.presentation q) τ (C.componentCoefficient t Y ω) x‖ ≤
          c * s.model.literalXi s.isCompact s.iwasawa x

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
