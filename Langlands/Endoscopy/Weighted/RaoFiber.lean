import Langlands.Endoscopy.Weighted.InnerOrbit
import Langlands.Endoscopy.Weighted.RaoCover

/-! # Centralizer fibers from face data independent of the representative -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal Pointwise

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

attribute [local instance] twistedHeightTopology radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace


universe t e v y w z r u₁ v₁

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
  {G M D MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine D.X.left] [IsAffine MD.X.left] [IsTopologicalGroup (rationalPoints D)]
  [BorelSpace (rationalPoints D)] [SecondCountableTopology (rationalPoints D)]
  {X : Type v} {Y : Type y} [TopologicalSpace Y]
  {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E} {Ω : Type} [Fintype Ω]
  {Z : Subgroup (rationalPoints G)} {A : Subgroup (rationalPoints D)}

/-- A Levi orbit and compatible parabolic measures for one selected face.
The test field of `W₀` is unused and may be replaced by any compact average. -/
def RaoFace (S : Finset (I → ℤ)) (P : MovingOrbit F I B Z)
    (C : CentralizerHeightData B U M R' b BD UD MD R a) (incl : Y → X)
    (σ : Measure (LeftQuotient A)) (Q V : Finset E) (α : Ω → E) (t : Torus F I → Ω → ℝ) : Prop :=
  ∃ (L : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffine L.X.left)
    (T : TwistedHeightData B U L R' (faceSpace R' b Q))
    (N : Type w) (_ : Group N) (_ : TopologicalSpace N) (_ : IsTopologicalGroup N)
    (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : T2Space N) (_ : LocallyCompactSpace N)
    (_ : SecondCountableTopology N) (Y₀ : Type z) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀)
    (B₀ : TwistedSpace N Y₀) (A₀ : Subgroup N) (J : ParabolicMeasures BD B₀ A₀ A)
    (H : Subgroup N) (le : A₀ ≤ H) (W₀ : MovingOrbit F I B₀ H),
    let ω := P.ω.comp C.j
    CoarseIwasawa C.twisted Q T ∧ σ = J.r.ν ∧ J.P.U ≤ ω.ker ∧ J.P.K ≤ UD.K ∧
    W₀.ω = ω.comp J.P.i.toMonoidHom ∧
    (∃ (M₁ : Type u₁) (_ : Group M₁) (_ : TopologicalSpace M₁) (_ : IsTopologicalGroup M₁)
      (_ : MeasurableSpace M₁) (_ : BorelSpace M₁) (_ : T2Space M₁) (_ : LocallyCompactSpace M₁)
      (_ : SecondCountableTopology M₁) (Y₁ : Type v₁) (_ : TopologicalSpace Y₁) (_ : T2Space Y₁)
      (B₁ : TwistedSpace M₁ Y₁) (A₁ : Subgroup M₁) (δ : Torus F I → ℝ≥0)
      (U₁ : ParabolicMotion B₀ B₁ A₁ H (𝓝[positions F S] 1) δ) (ν : OrbitMeasure U₁.D.dg A₀),
      U₁.D.dm.IsMulRightInvariant ∧ ν.ν = J.l.ν ∧ Nonempty (Components le ν U₁.D.r) ∧
      (∀ᶠ h in 𝓝[positions F S] 1, U₁.D.P.j (U₁.p h) = W₀.p h) ∧
      RaoGeometry.{t,e,w,z,u₁,v₁} U₁ W₀) ∧
    (∀ (l : N) (n : J.P.U),
      (∃ u ∈ T.N Q, ∃ r, C.j (J.P.i l * n.val) = u * T.embedM r) ∧
      ∀ B' ∈ parabolics R a, V ⊆ B' → J.P.i l * n.val * (J.P.i l)⁻¹ ∈ C.centralizer.N B') ∧
    ∀ᶠ h in 𝓝[positions F S] 1, P.p h = incl (J.P.j (W₀.p h)) ∧
      LeviControl.{t,y,t,t,r} BD C.centralizer.embedM.range A J.r.ν ω (J.P.j (W₀.p h)) ∧
      (∃ u : ℝ≥0, J.P.Jacobian (W₀.p h) u ∧ P.δ h = W₀.δ h * (u : ℂ)) ∧
      ∀ l, W₀.v h l = retainedWeight R a (C.centralizer.height (J.P.i l)) α (t h) V

/-- One set of face data gives the parabolic expansion along every outer
fiber. Near one the equality is an equality of functions on the quotient. -/
def RaoFiberStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G M D MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [IsAffine D.X.left] [IsAffine MD.X.left] [IsTopologicalGroup (rationalPoints G)]
    [IsTopologicalGroup (rationalPoints D)] [BorelSpace (rationalPoints D)]
    [SecondCountableTopology (rationalPoints D)] [LocallyCompactSpace (rationalPoints D)]
    [T2Space (rationalPoints D)] {X : Type v} [TopologicalSpace X] [T2Space X]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R' R : Finset E} {b a : Submodule ℝ E} (C : CentralizerHeightData B U M R' b BD UD MD R a)
    {Z H : Subgroup (rationalPoints G)} {A : Subgroup (rationalPoints D)}
    (P : MovingOrbit F I B Z) (j : rationalPoints D ≃ₜ* H) (incl : Y → X)
    (σ : Measure (LeftQuotient A)),
    (∀ x, (j x).val = C.j x) → B.IsTopological → Topology.IsClosedEmbedding incl →
    (∀ x y, incl (BD.conj x y) = B.conj (C.j x) (incl y)) →
    P.f = U.test B → (∀ k ∈ U.K, P.ω k = 1) → A ≤ C.centralizer.embedM.range →
    (∀ x, ‖(P.ω x : ℂ)‖ = 1) → Dense (positions F S) →
    IsRootSet R' → IsLeviSpace R' b → IsRootSet R → IsLeviSpace R a → b ≤ a →
    (∀ x, IsPositiveOrthogonalSet R' b (-C.twisted.height x)) →
    (∀ x, IsPositiveOrthogonalSet R a (-C.centralizer.height x)) →
    ∀ (D₀ : FaceSections R' R b a) (Ω : Type) [Fintype Ω] (β α : Ω → E) (c : Ω → ℝ),
    ProjectsRoots R' R b β α c → ∀ (t : Torus F I → Ω → ℝ),
    (∀ᶠ h in 𝓝[positions F S] 1, ∀ x, P.f (B.conj x (P.p h)) ≠ 0 →
      P.v h x = twistedWeight R' b (modified b (C.twisted.height x) β (c * t h))) →
    (∀ Q ∈ faces R' b, ∀ J ∈ D₀.support Q,
      RaoFace.{t,e,v,y,w,z,r,u₁,v₁} S P C incl σ Q (D₀.selected Q J) α t) →
    ∀ g, ∃ u ∈ Submodule.span ℂ (parabolicTerms.{t,max w u₁,e,t,y,w,z} S A σ P.δ),
      ∀ᶠ h in 𝓝[positions F S] 1, outerFiber j (P.integrand h) g = u h

end Langlands.Endoscopy.Weighted.Unramified
