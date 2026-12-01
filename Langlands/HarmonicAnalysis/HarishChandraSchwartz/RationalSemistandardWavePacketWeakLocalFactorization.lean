import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularization

/-! # The local factorization of the regularized inner integrals

Waldspurger's proof of assertion (8) in VI.4.1(ii) reduces the bound and the limit of the
inner integrals `Y(ω, ε)` to their behaviour near each point `(ω₀, 0)` of `O × [0, ∞[`. Near
such a point, `Y` is a finite sum of products `ζ(ω, ε) y(ω, ε)`, where `y` is continuous up to
`ε = 0`, `ζ` is bounded and tends to `1` as `ε → 0⁺` off a null set, and the values `y(ω, 0)`
add up to the limit `γ(G|M) c(G|M)² Σ_s E^M_M[(°c_{P'|P}(s, ω)ψ_ω)(1, 1)](m)`. This module
states that local factorization as a proposition. It does not prove it.
-/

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

/-- **The local factorization of the regularized inner integrals** (Waldspurger VI.4.1, proof
of (ii), pp. 311–313: the claim at the foot of p. 312 that `Y(χ_λ, ε) = ζ(λ, ε) y(λ, ε)` near
`(0, 0)` with `y` continuous and `ζ` bounded, summed over `s ∈ W(G|M)` and over the finite
decomposition `ψ_{ω⊗χ} = Σ_i φ_i(χ)(v_i ⊗ v̌_i)`, together with the limit (10) and its
identification through IV.3 (4) and `μ = γ(G|M)² c(G|M)² j⁻¹`). Under the hypotheses of
`CommonLeviRegularizedWeakLimitStatement`, every point `ω₀` of the orbit has a neighbourhood
`N₀` with the following property. For some `ε₀ > 0`, finitely many functions `ζ_k` and `y_k`
on `O × ℝ` and a real `c`:

* each `y_k` is continuous on `N₀ × [0, ε₀[`;
* `‖ζ_k(ω, ε)‖ ≤ c` for `ω ∈ N₀` and `0 < ε < ε₀`;
* at almost every `ω ∈ N₀`, every `ζ_k(ω, ε)` tends to `1` as `ε → 0⁺`;
* at almost every `ω ∈ N₀`, `Y(ω, ε) = Σ_k ζ_k(ω, ε) y_k(ω, ε)` for all `0 < ε < ε₀`;
* at almost every `ω ∈ N₀`, `Σ_k y_k(ω, 0)` is `γ(G|M) c(G|M)²` times the sum over Weyl
  conjugates of the normalized comparisons at the pair of identities. -/
def CommonLeviRegularizedWeakLocalFactorizationStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ τ : Fˣ, Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i),
    q.levi = t.1.levi → LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t) →
    letI := hG.finite_relativeWeylGroup i hi
    let W := SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)
    ∀ (lift : W → C.Lift t q),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      ∀ (hFactor : OppositeIwasawaFactorization (C.presentation q) K) (v : Sections t)
        (m : levi q) (ω₀ : GlobalForm.OrbitPoint a ha mu t),
        ∃ N₀ ∈ 𝓝 ω₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∃ (n : ℕ) (ζ y : Fin n → GlobalForm.OrbitPoint a ha mu t → ℝ → ℂ) (c : ℝ),
            (∀ k, ContinuousOn (fun x : GlobalForm.OrbitPoint a ha mu t × ℝ => y k x.1 x.2)
              (N₀ ×ˢ Set.Ico 0 ε₀)) ∧
            (∀ k, ∀ ω ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ζ k ω ε‖ ≤ c) ∧
            (∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t, ω ∈ N₀ →
              ∀ k, Tendsto (ζ k ω) (𝓝[>] 0) (𝓝 1)) ∧
            (∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t, ω ∈ N₀ →
              ∀ ε ∈ Set.Ioo 0 ε₀,
                commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω =
                  ∑ k, ζ k ω ε * y k ω ε) ∧
            (∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t, ω ∈ N₀ →
              ∑ k, y k ω 0 =
                sourceWeylScale hG C.presentation hK t.1 •
                  semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
                    (fun w => constantTermWeylOrbit C (lift w) v ω 1 m))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
