import Langlands.Endoscopy.Weighted.RegularSupport
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Endoscopy.Weighted.TwistedJordan

/-! # The unit integral off the conjugates of the twisted unit

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1 (1), p. 147,
for the group integral `twistedUnitIntegral` of the twisted hyperspecial unit,
with compactness tested in an overgroup through a `TwistedRealization`.
-/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration

universe u v w s l r t

/-- Three assertions about a twisted compact open unit `U`, whose coset is
`K̃ = {k · origin | k ∈ K}`, and its unit integral `twistedUnitIntegral`.
Compactness of a point `x` means `IsCompactElement (j x)` for a realization
`j` of the twisted space in a Hausdorff topological overgroup.

1. At a point `δ` whose `G`-conjugacy class does not meet `K̃`, the unit
   integral vanishes, for every discriminant argument, centralizer subgroup,
   quotient measure, character and weight.
2. Compactness is invariant under conjugation, and if the origin of `U` is
   compact then every point of `K̃` is compact.
3. Take representatives `δ q` of the rational Levi classes in a matching locus,
   and let the summand integral be the unit integral at `δ q`. Suppose the
   origin of `U` is compact, a compact element of the locus forces `γ` to be
   compact, and a nonempty locus forces a diagram. Then the transferred sum
   vanishes if `γ` is not compact, and if there is no diagram. -/
def UnitIntegralVanishingStatement : Prop :=
  ∀ {G : Type u} {X : Type v} {Hov : Type t} [Group G] [TopologicalSpace G]
    [Group Hov] [TopologicalSpace Hov] [IsTopologicalGroup Hov] [T2Space Hov]
    (B : TwistedSpace G X) (i : G →* Hov) (j : X → Hov)
    (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : Type l} [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] (U : TwistedUnit B)
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (roots : Finset E) (a : Submodule ℝ E) (height : G → Finset E → a) (ω : G →* ℂˣ),
    (∀ (σ : L ≃ₗ[F] L) (δ : X) (H : Subgroup G) (hH : H ≤ B.centralizer δ)
      [MeasurableSpace (LeftQuotient H)] (ν : Measure (LeftQuotient H))
      (hω : ∀ h : H, ω h = 1)
      (hv : ∀ h : H, ∀ g, twistedWeight roots a (height (h.val * g)) =
        twistedWeight roots a (height g)),
      (∀ g : G, B.conj g δ ∉ (fun k => B.left k U.origin) '' (U.K : Set G)) →
      twistedUnitIntegral B F σ U δ H hH ν ω hω roots a height hv = 0) ∧
    (TwistedRealization B i j →
      (∀ (g : G) (x : X), IsCompactElement (j (B.conj g x)) ↔ IsCompactElement (j x)) ∧
      (IsCompactElement (j U.origin) →
        ∀ k ∈ U.K, IsCompactElement (j (B.left k U.origin)))) ∧
    (∀ {Q : Type r} [Fintype Q] (M : Subgroup G) (locus : Set X) (δ : Q → X)
      (connected : Q → Subgroup G) (hH : ∀ q, connected q ≤ B.centralizer (δ q))
      [∀ q, MeasurableSpace (LeftQuotient (connected q))]
      (ν : ∀ q, Measure (LeftQuotient (connected q))) (σ : Q → L ≃ₗ[F] L)
      (hω : ∀ q, ∀ h : connected q, ω h = 1)
      (hv : ∀ q, ∀ h : connected q, ∀ g, twistedWeight roots a (height (h.val * g)) =
        twistedWeight roots a (height g))
      (Δ : Q → ℂ) (γCompact diagram : Prop),
      TwistedRealization B i j →
      IsCompactElement (j U.origin) →
      MatchingRepresentatives B M locus δ →
      (∀ x ∈ locus, IsCompactElement (j x) → γCompact) →
      ((∃ x, x ∈ locus) → diagram) →
      (¬ γCompact → transferredRegularSum B δ connected Δ (fun q =>
        twistedUnitIntegral B F (σ q) U (δ q) (connected q) (hH q) (ν q) ω (hω q)
          roots a height (hv q)) = 0) ∧
      (¬ diagram → transferredRegularSum B δ connected Δ (fun q =>
        twistedUnitIntegral B F (σ q) U (δ q) (connected q) (hH q) (ν q) ω (hω q)
          roots a height (hv q)) = 0))

end Langlands.Endoscopy.Weighted
