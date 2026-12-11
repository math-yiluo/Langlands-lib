import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.SphericalFunction

/-!
# The Harish-Chandra majorant on the opposite radical

For `η` in the open positive chamber of `𝔞*`, the function
`g ↦ exp (-(η + ρ)(H_P(g))) Ξ_M(m_P(g))` on `G = K M A N` is integrable along the opposite
radical `N̄`, uniformly for left translates by a compact set (Borel–Wallach 2000, IV.4.2,
printed p. 84; Wallach 1988, Theorem 4.5.6, printed p. 129, as used in the proof of
Lemma 5.3.1, printed p. 144).
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For an inner-type group, Iwasawa coordinates `d` of `M`, a real form `η` positive on the
trace duals of the positive roots, a Haar measure `μ` on `N̄` and a compact set `C ⊆ G`, one
integrable function on `N̄` dominates `exp (-(η + ρ)(H(s))) Ξ_M(m(s))` for every `g ∈ C`
and `n ∈ N̄`, where `s ∈ Z_G(A) N` is the chosen factor in `g n = k s` with `k ∈ K`, `H(s)`
its `𝔞`-coordinate and `m(s)` its `M`-component. -/
def OppositeRadicalXiMajorantStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (d : P.zeroLevi.IwasawaCoordinates)
    (η : Module.Dual ℝ P.splitPart),
    (∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < η H) →
    let N := P.coverNbar (MonoidHom.id G)
    letI : MeasurableSpace N := borel N
    ∀ μ : Measure N, μ.IsHaarMeasure →
      ∀ C : Set G, IsCompact C →
        ∃ h : N → ℝ, Integrable h μ ∧
          ∀ g ∈ C, ∀ n : N,
            Real.exp (-((η + P.rho) (P.splitCoord (P.inducingLevi (P.inducingPart (g * n)))))) *
                RealReductiveGroup.sphericalXi d
                  (P.zeroLeviPart (P.inducingLevi (P.inducingPart (g * n)))) ≤ h n

end Langlands.RealReductive
