import Langlands.Endoscopy.Weighted.OuterFiber
import Langlands.Endoscopy.Weighted.IwasawaChange

/-! # The inner orbital integrals in centralizer descent -/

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

universe t m e v y w z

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

/-- A chart for one face and one contributing Levi space. The two weight
factors are given only in their respective Iwasawa coordinates. -/
def IwasawaPiece (S : Finset (I → ℤ)) (P : MovingOrbit F I B Z)
    (C : CentralizerHeightData B U M R' b BD UD MD R a) (g : rationalPoints G)
    (ν : Measure (LeftQuotient A)) (Q V : Finset E) (f : E → ℂ) (α : Ω → E)
    (t : Torus F I → Ω → ℝ) (W : MovingOrbit F I BD A) : Prop :=
  ∃ (L : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffine L.X.left)
    (T : TwistedHeightData B U L R' (faceSpace R' b Q))
    (N : Type w) (_ : Group N) (_ : TopologicalSpace N) (_ : IsTopologicalGroup N)
    (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : T2Space N) (_ : LocallyCompactSpace N)
    (_ : SecondCountableTopology N) (Y₀ : Type z) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀)
    (B₀ : TwistedSpace N Y₀) (A₀ : Subgroup N) (J : ParabolicMeasures BD B₀ A₀ A)
    (W₀ : MovingOrbit F I B₀ A₀) (φ : SchwartzBruhat Y),
    let c := fun k : J.P.K => f (T.height (C.j k.val * g) Q : E)
    CoarseIwasawa C.twisted Q T ∧ ν = J.r.ν ∧ W.f = ⇑φ ∧ W.ω = P.ω.comp C.j ∧
    Continuous (fun x => (W.ω x : ℂ)) ∧ J.P.U ≤ W.ω.ker ∧ J.P.K ≤ UD.K ∧
    W₀.f = J.compactConstant W.ω c φ ∧ W₀.ω = W.ω.comp J.P.i.toMonoidHom ∧
    W₀.Cover.{t,m,e,w,z} S J.l.ν ∧
    (∀ x, ∃ (l : N) (n : J.P.U) (k : J.P.K), x = J.P.i l * (n.val * k.val)) ∧
    (∀ (l : N) (n : J.P.U),
      (∃ u ∈ T.N Q, ∃ r, C.j (J.P.i l * n.val) = u * T.embedM r) ∧
      ∀ B' ∈ parabolics R a, V ⊆ B' → J.P.i l * n.val * (J.P.i l)⁻¹ ∈ C.centralizer.N B') ∧
    ∀ᶠ h in 𝓝[positions F S] 1, W.δ h = P.δ h ∧ W.p h = J.P.j (W₀.p h) ∧
      (∃ u : ℝ≥0, J.P.Jacobian (W₀.p h) u ∧ W.δ h = W₀.δ h * (u : ℂ)) ∧
      Integrable (W.integrand h) ν ∧
      (∀ x, W.f (BD.conj x (W.p h)) = P.f (B.conj (C.j x * g) (P.p h))) ∧
      ∀ (l : N) (n : J.P.U) (k : J.P.K),
        let x := J.P.i l * (n.val * k.val)
        W.f (BD.conj x (W.p h)) ≠ 0 →
          W.v h x = W₀.v h l * c k ∧
          W₀.v h l = retainedWeight R a (C.centralizer.height (J.P.i l)) α (t h) V

/-- The expansion required by `MovingOrbit.Outer` at one representative.
The character at the representative contributes a constant scalar. -/
def IwasawaFiberStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G M D MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [IsAffine D.X.left] [IsAffine MD.X.left] [IsTopologicalGroup (rationalPoints G)]
    [IsTopologicalGroup (rationalPoints D)] [BorelSpace (rationalPoints D)]
    [SecondCountableTopology (rationalPoints D)] {X : Type v} {Y : Type y}
    [TopologicalSpace Y] [T2Space Y] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R' R : Finset E} {b a : Submodule ℝ E} (C : CentralizerHeightData B U M R' b BD UD MD R a),
    IsRootSet R' → IsLeviSpace R' b → IsRootSet R → IsLeviSpace R a → b ≤ a →
    ∀ (D₀ : FaceSections R' R b a) (f : Finset E → E → ℂ), SeparateHeights R' b f →
    ∀ (Ω : Type) [Fintype Ω] (β α : Ω → E) (c : Ω → ℝ), ProjectsRoots R' R b β α c →
    ∀ (t : Torus F I → Ω → ℝ) {Z H : Subgroup (rationalPoints G)} {A : Subgroup (rationalPoints D)}
      (P : MovingOrbit F I B Z) (j : rationalPoints D ≃ₜ* H), (∀ x, (j x).val = C.j x) →
    ∀ (g : rationalPoints G) (ν : Measure (LeftQuotient A)),
    (∀ x, IsPositiveOrthogonalSet R' b (-C.twisted.height (C.j x * g)) ∧
      IsPositiveOrthogonalSet R' b (-C.twisted.height (C.j x)) ∧
      IsPositiveOrthogonalSet R a (-C.centralizer.height x)) →
    (∀ᶠ h in 𝓝[positions F S] 1, ∀ x, P.f (B.conj (C.j x * g) (P.p h)) ≠ 0 →
      P.v h (C.j x * g) = twistedWeight R' b (modified b (C.twisted.height (C.j x * g)) β (c * t h))) →
    (∀ Q ∈ faces R' b, ∀ J ∈ D₀.support Q, ∃ W,
      IwasawaPiece.{t,m,e,v,y,w,z} S P C g ν Q (D₀.selected Q J) (f Q) α t W) →
    ∃ u ∈ Submodule.span ℂ (parabolicTerms.{t,m,e,t,y,w,z} S A ν P.δ),
      ∀ᶠ h in 𝓝[positions F S] 1, outerFiber j (P.integrand h) g = u h

end Langlands.Endoscopy.Weighted.Unramified
