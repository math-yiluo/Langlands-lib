import Langlands.Endoscopy.Weighted.RelativeWeight

/-! # A parabolic contribution with separate compact subgroups -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe t m e u v d y w z r s₀ r₀

variable {F : Type t} [Field F] {I : Type} {G : Type u} [Group G] [TopologicalSpace G]
  {X : Type v} {B : TwistedSpace G X} {Z : Subgroup G}
  {D : Type d} [Group D] [TopologicalSpace D] {Y : Type y} {BD : TwistedSpace D Y}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E} {U : TwistedUnit B}
  {j : D →* G} {Ω : Type} [Fintype Ω]

/-- Two height systems for a homomorphism from the centralizer. Only the
translation by the centralizer Levi is compared globally. -/
structure RelativeHeights (U : TwistedUnit B) (j : D →* G) (R' R : Finset E)
    (b a : Submodule ℝ E) where
  K : G → Finset E → b
  H : D → Finset E → a
  M : Subgroup D
  κ : OpenSubgroup D
  compact : IsCompact (κ : Set D)
  right : ∀ x k, k ∈ U.K → K (x * k) = K x
  innerRight : ∀ x k, k ∈ κ → H (x * k) = H x
  positive : ∀ x, IsPositiveOrthogonalSet R a (-H x)
  shift : ∀ l : M, ∃ d : a,
    (∀ x, ∀ S ∈ parabolics R a, H (l.val * x) S = d + H x S) ∧
    (∀ g, ∀ P ∈ parabolics R' b, K (j l.val * g) P = b.orthogonalProjectionOnto (d : E) + K g P)

/-- The contribution on the inner quotient, with the character at the outer
representative kept outside. -/
def relativeIntegrand (P : MovingOrbit F I B Z) (C : RelativeHeights U j R' R b a)
    (g : G) (A : Subgroup D) (Q V : Finset E) (f : E → ℂ) (α : Ω → E)
    (t : Torus F I → Ω → ℝ) (h : Torus F I) (q : LeftQuotient A) : ℂ :=
  let x := q.out
  P.f (B.conj (j x * g) (P.p h)) * (P.ω (j x) : ℂ) *
    relativeWeight R' R b a (C.K (j x * g)) (C.H x) α (t h) Q V f

/-- Parabolic additivity of projected heights and agreement of the Levi
characters on the selected parabolic. -/
def RelativeHeights.OnFace [MeasurableSpace D] [TopologicalSpace Y]
    {N : Type w} [Group N] [TopologicalSpace N] [MeasurableSpace N]
    {Y₀ : Type z} [TopologicalSpace Y₀] {B₀ : TwistedSpace N Y₀}
    (C : RelativeHeights U j R' R b a) (Q V : Finset E) (J : ParabolicChart BD B₀) : Prop :=
  J.K ≤ C.κ.toSubgroup ∧ ∀ (l : N) (n : J.U),
    let x := J.i l * n.val
    (∀ S ∈ parabolics R a, V ⊆ S → C.H x S = C.H (J.i l) S) ∧
    ∀ P ∈ parabolics R' b, Q ⊆ P →
      let π := (faceSpace R' b Q).starProjection
      (∀ g, π (C.K (j x * g) P : E) = π (C.K (j x) P : E) + π (C.K g P : E)) ∧
      ∀ S ∈ parabolics R a, V ⊆ S → π (C.K (j x) P : E) = π (C.H x S : E)

/-- A covered Levi orbit for every compactly supported locally constant test
suffices to construct a generically integrable parabolic term. -/
def RelativeParabolicStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {I : Type} [Fintype I] (S : Finset (I → ℤ))
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type v} [TopologicalSpace X] [T2Space X] {B : TwistedSpace G X} {U : TwistedUnit B}
    {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D]
    [BorelSpace D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] {BD : TwistedSpace D Y}
    {Z : Subgroup G} {A : Subgroup D} {j : D →* G}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R' R : Finset E} {b a : Submodule ℝ E} (C : RelativeHeights U j R' R b a)
    (P : MovingOrbit F I B Z) (incl : Y → X), B.IsTopological → Continuous j →
    IsClosedEmbedding incl → (∀ x y, incl (BD.conj x y) = B.conj (j x) (incl y)) →
    P.f = U.test B → (∀ k ∈ U.K, P.ω k = 1) → A ≤ C.M →
    IsRootSet R' → IsRootSet R → IsLeviSpace R a →
    ∀ Q ∈ faces R' b, ∀ V ∈ faces R a, ∀ (Ω : Type) [Fintype Ω] (α : Ω → E)
      (t : Torus F I → Ω → ℝ)
      {N : Type w} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N]
      [BorelSpace N] [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      {Y₀ : Type z} [TopologicalSpace Y₀] [T2Space Y₀]
      {B₀ : TwistedSpace N Y₀} {A₀ : Subgroup N} (J : ParabolicMeasures BD B₀ A₀ A)
      (W₀ : MovingOrbit F I B₀ A₀),
    let ω := P.ω.comp j
    C.OnFace Q V J.P → J.P.U ≤ ω.ker → W₀.ω = ω.comp J.P.i.toMonoidHom →
    (∀ φ : SchwartzBruhat Y₀, MovingOrbit.Cover.{t,m,e,w,z} { W₀ with f := φ } S J.l.ν) →
    (∀ᶠ h in 𝓝[positions F S] 1, P.p h = incl (J.P.j (W₀.p h)) ∧
      LeviControl.{d,y,r,s₀,r₀} BD C.M A J.r.ν ω (J.P.j (W₀.p h)) ∧
      (∃ u : ℝ≥0, J.P.Jacobian (W₀.p h) u ∧ P.δ h = W₀.δ h * (u : ℂ)) ∧
      ∀ l, W₀.v h l = retainedWeight R a (C.H (J.P.i l)) α (t h) V) →
    ∀ (g : G) (f : E → ℂ), ∃ w ∈ parabolicTerms.{t,m,e,d,y,w,z} S A J.r.ν P.δ,
      ∀ᶠ h in 𝓝[positions F S] 1, relativeIntegrand P C g A Q V f α t h = w h

end Langlands.Endoscopy.Weighted.Unramified
