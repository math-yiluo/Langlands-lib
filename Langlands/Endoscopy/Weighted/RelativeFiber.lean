import Langlands.Endoscopy.Weighted.RelativeParabolic
import Langlands.Endoscopy.Weighted.RaoCover

/-! # Descent on the inner quotient with independent compact subgroups -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe t e v y w z r u₁ v₁

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] {G : Type t} [Group G] [TopologicalSpace G] {X : Type v}
  {D : Type t} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D]
  [BorelSpace D] [SecondCountableTopology D] {Y : Type y} [TopologicalSpace Y]
  {B : TwistedSpace G X} {U : TwistedUnit B} {Z : Subgroup G} {A : Subgroup D} {j : D →* G}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E} {Ω : Type} [Fintype Ω]

/-- Measures, geometric data and character laws at one selected face. No
compact average is prescribed as the test on the smaller orbit. -/
def RelativeRaoFace (S : Finset (I → ℤ)) (P : MovingOrbit F I B Z)
    (C : RelativeHeights U j R' R b a) (BD : TwistedSpace D Y) (incl : Y → X)
    (σ : Measure (LeftQuotient A)) (Q V : Finset E) (α : Ω → E) (t : Torus F I → Ω → ℝ) : Prop :=
  ∃ (N : Type w) (_ : Group N) (_ : TopologicalSpace N) (_ : IsTopologicalGroup N)
    (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : T2Space N) (_ : LocallyCompactSpace N)
    (_ : SecondCountableTopology N) (Y₀ : Type z) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀)
    (B₀ : TwistedSpace N Y₀) (A₀ : Subgroup N) (J : ParabolicMeasures BD B₀ A₀ A)
    (H : Subgroup N) (le : A₀ ≤ H) (W₀ : MovingOrbit F I B₀ H),
    let ω := P.ω.comp j
    C.OnFace Q V J.P ∧ σ = J.r.ν ∧ J.P.U ≤ ω.ker ∧
    W₀.ω = ω.comp J.P.i.toMonoidHom ∧
    (∃ (M₁ : Type u₁) (_ : Group M₁) (_ : TopologicalSpace M₁) (_ : IsTopologicalGroup M₁)
      (_ : MeasurableSpace M₁) (_ : BorelSpace M₁) (_ : T2Space M₁) (_ : LocallyCompactSpace M₁)
      (_ : SecondCountableTopology M₁) (Y₁ : Type v₁) (_ : TopologicalSpace Y₁) (_ : T2Space Y₁)
      (B₁ : TwistedSpace M₁ Y₁) (A₁ : Subgroup M₁) (δ : Torus F I → ℝ≥0)
      (U₁ : ParabolicMotion B₀ B₁ A₁ H (𝓝[positions F S] 1) δ) (ν : OrbitMeasure U₁.D.dg A₀),
      U₁.D.dm.IsMulRightInvariant ∧ ν.ν = J.l.ν ∧ Nonempty (Components le ν U₁.D.r) ∧
      (∀ᶠ h in 𝓝[positions F S] 1, U₁.D.P.j (U₁.p h) = W₀.p h) ∧
      RaoGeometry.{t,e,w,z,u₁,v₁} U₁ W₀) ∧
    ∀ᶠ h in 𝓝[positions F S] 1, P.p h = incl (J.P.j (W₀.p h)) ∧
      LeviControl.{t,y,t,t,r} BD C.M A J.r.ν ω (J.P.j (W₀.p h)) ∧
      (∃ u : ℝ≥0, J.P.Jacobian (W₀.p h) u ∧ P.δ h = W₀.δ h * (u : ℂ)) ∧
      ∀ l, W₀.v h l = retainedWeight R a (C.H (J.P.i l)) α (t h) V

/-- A finite linear combination of generically integrable parabolic terms
on the specified quotient, valid at each outer representative. -/
def RelativeFiberStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {I : Type} [Fintype I] (S : Finset (I → ℤ))
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type v} [TopologicalSpace X] [T2Space X] {B : TwistedSpace G X} {U : TwistedUnit B}
    {D : Type t} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D]
    [BorelSpace D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] (BD : TwistedSpace D Y)
    {Z H : Subgroup G} {A : Subgroup D} {j : D →* G}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R' R : Finset E} {b a : Submodule ℝ E} (C : RelativeHeights U j R' R b a)
    (P : MovingOrbit F I B Z) (q : D ≃ₜ* H) (incl : Y → X) (σ : Measure (LeftQuotient A)),
    (∀ x, (q x).val = j x) → B.IsTopological → IsClosedEmbedding incl →
    (∀ x y, incl (BD.conj x y) = B.conj (j x) (incl y)) →
    P.f = U.test B → (∀ k ∈ U.K, P.ω k = 1) → A ≤ C.M →
    (∀ x, ‖(P.ω x : ℂ)‖ = 1) → Dense (positions F S) →
    IsRootSet R' → IsLeviSpace R' b → IsRootSet R → IsLeviSpace R a → b ≤ a →
    (∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β) →
    (∀ x, IsPositiveOrthogonalSet R' b (-C.K x)) →
    ∀ (D₀ : FaceSections R' R b a) (Ω : Type) [Fintype Ω] (β α : Ω → E) (c : Ω → ℝ),
    ProjectsRoots R' R b β α c → ∀ (t : Torus F I → Ω → ℝ),
    (∀ᶠ h in 𝓝[positions F S] 1, ∀ x, P.f (B.conj x (P.p h)) ≠ 0 →
      P.v h x = twistedWeight R' b (modified b (C.K x) β (c * t h))) →
    (∀ Q ∈ faces R' b, ∀ L ∈ D₀.support Q,
      RelativeRaoFace.{t,e,v,y,w,z,r,u₁,v₁} S P C BD incl σ Q (D₀.selected Q L) α t) →
    ∀ g, ∃ u ∈ Submodule.span ℂ (parabolicTerms.{t,max w u₁,e,t,y,w,z} S A σ P.δ),
      ∀ᶠ h in 𝓝[positions F S] 1, outerFiber q (P.integrand h) g = u h

end Langlands.Endoscopy.Weighted.Unramified
