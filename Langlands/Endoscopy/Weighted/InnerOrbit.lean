import Langlands.Endoscopy.Weighted.IwasawaFiber
import Langlands.Endoscopy.Weighted.LeviControl

/-! # Construction of the orbit on the centralizer -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

attribute [local instance] twistedHeightTopology radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y w z r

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

/-- Use the difference of the two coarse heights before choosing any
parabolic coordinates on the centralizer. -/
def innerWeight (C : CentralizerHeightData B U M R' b BD UD MD R a)
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left] {Q : Finset E}
    (T : TwistedHeightData B U L R' (faceSpace R' b Q)) (g : rationalPoints G)
    (V : Finset E) (f : E → ℂ) (α : Ω → E) (t : Ω → ℝ) (x : rationalPoints D) : ℂ :=
  retainedWeight R a (C.centralizer.height x) α t V *
    f ((T.height (C.j x * g) Q : E) - (T.height (C.j x) Q : E))

/-- A common translation of the chamber heights does not affect the
modified weight on the selected face, even for signed parameters. -/
def RetainedTranslationStatement : Prop :=
  ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (V : Finset E), V ∈ faces R a → ∀ (H H' : Finset E → a),
    IsPositiveOrthogonalSet R a (-H) → IsPositiveOrthogonalSet R a (-H') →
    (∃ d, ∀ P ∈ parabolics R a, H' P = d + H P) →
    ∀ (Ω : Type) [Fintype Ω] (α : Ω → E) (t : Ω → ℝ),
      retainedWeight R a H' α t V = retainedWeight R a H α t V

/-- Restrict the twisted unit and build the orbit for a single face
from a covered orbit on the corresponding Levi. -/
def InnerOrbitPieceStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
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
    {Z : Subgroup (rationalPoints G)} {A : Subgroup (rationalPoints D)}
    (P : MovingOrbit F I B Z) (g : rationalPoints G) (incl : Y → X),
    B.IsTopological → Continuous C.j → Topology.IsClosedEmbedding incl →
    (∀ x y, incl (BD.conj x y) = B.conj (C.j x) (incl y)) →
    P.f = U.test B → (∀ k ∈ U.K, P.ω k = 1) → A ≤ C.centralizer.embedM.range →
    IsRootSet R → IsLeviSpace R a → (∀ x, IsPositiveOrthogonalSet R a (-C.centralizer.height x)) →
    ∀ (Q V : Finset E), V ∈ faces R a → ∀ (f : E → ℂ) (Ω : Type) [Fintype Ω] (α : Ω → E)
      (t : Torus F I → Ω → ℝ) {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left]
      (T : TwistedHeightData B U L R' (faceSpace R' b Q)), CoarseIwasawa C.twisted Q T →
    ∀ {N : Type w} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N]
      [BorelSpace N] [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      {Y₀ : Type z} [TopologicalSpace Y₀] [T2Space Y₀]
      {B₀ : TwistedSpace N Y₀} {A₀ : Subgroup N} (J : ParabolicMeasures BD B₀ A₀ A)
      (W₀ : MovingOrbit F I B₀ A₀),
    let ω := P.ω.comp C.j
    let φ := fun y => P.f (B.conj g (incl y))
    let c := fun k : J.P.K => f (T.height (C.j k.val * g) Q : E)
    J.P.U ≤ ω.ker → J.P.K ≤ UD.K → W₀.f = J.compactConstant ω c φ →
    W₀.ω = ω.comp J.P.i.toMonoidHom → W₀.Cover.{t,m,e,w,z} S J.l.ν →
    (∀ x, ∃ (l : N) (n : J.P.U) (k : J.P.K), x = J.P.i l * (n.val * k.val)) →
    (∀ (l : N) (n : J.P.U),
      (∃ u ∈ T.N Q, ∃ r, C.j (J.P.i l * n.val) = u * T.embedM r) ∧
      ∀ B' ∈ parabolics R a, V ⊆ B' → J.P.i l * n.val * (J.P.i l)⁻¹ ∈ C.centralizer.N B') →
    (∀ᶠ h in 𝓝[positions F S] 1, P.p h = incl (J.P.j (W₀.p h)) ∧
      LeviControl.{t,y,t,t,r} BD C.centralizer.embedM.range A J.r.ν ω (J.P.j (W₀.p h)) ∧
      (∃ u : ℝ≥0, J.P.Jacobian (W₀.p h) u ∧ P.δ h = W₀.δ h * (u : ℂ)) ∧
      ∀ l, W₀.v h l = retainedWeight R a (C.centralizer.height (J.P.i l)) α (t h) V) →
    ∃ W : MovingOrbit F I BD A, W.p = J.P.j ∘ W₀.p ∧ W.ω = ω ∧ W.f = φ ∧ W.δ = P.δ ∧
      W.v = (fun h => innerWeight C T g V f α (t h)) ∧
      IwasawaPiece.{t,m,e,v,y,w,z} S P C g J.r.ν Q V f α t W

def InnerOrbitStatement : Prop :=
  RetainedTranslationStatement.{e} ∧ InnerOrbitPieceStatement.{t,m,e,v,y,w,z,r}

end Langlands.Endoscopy.Weighted.Unramified
