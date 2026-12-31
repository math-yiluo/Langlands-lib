import Langlands.Endoscopy.LieTrace.CartanApproximation
import Langlands.Endoscopy.LieTrace.FixedCartanTrace

/-! # The Fourier identity from eventual agreement on short pairs -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory QuotientIntegration SimultaneousTransfer Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances CompactlySupported _root_.Topology
universe u v

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)

/-- Geometric hypotheses for replacing a finite combination of cutoff
weights by the limiting weight on a Cartan. -/
def AgreesOnShortPairs (x : Space G) (hx : Regular G x)
    (V : LeftQuotient (torus G x) × LeftQuotient (torus G x) → ℂ)
    {I : ℕ → Type v} [∀ n, Fintype (I n)] (c : ∀ n, I n → ℂ)
    (b : ∀ n, I n → C_c(rationalPoints G, ℝ)) : Prop :=
  let π := leftQuotientMap (torus G x)
  let W := fun n j => fixedCutoff P x hx (b n j)
  Measurable V ∧ ∃ (L : rationalPoints G → ℕ) (D : ℝ) (m : ℕ), 0 ≤ D ∧
    (∀ p q, ‖V (π p, π q)‖ ≤ D * (1 + L p + L q) ^ m) ∧
    (∀ᶠ n in atTop, (∑ j, ‖c n j‖) ≤ D ∧ ∀ j p q, ‖W n j (π p, π q)‖ ≤ D * (n : ℝ) ^ m) ∧
    ∀ f g : SchwartzBruhat (Space G), ∃ a : ℝ, 0 < a ∧
      (∀ z : Cartan G x, Regular G z.val → ∀ p : rationalPoints G,
        f (p⁻¹ • z.val) ≠ 0 ∨ g (p⁻¹ • z.val) ≠ 0 →
        ∃ p', π p' = π p ∧ (L p' : ℝ) ≤ a * logScale z.val) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p q, (L p : ℝ) ≤ a * n → (L q : ℝ) ≤ a * n →
        ∑ j, c n j * W n j (π p, π q) = V (π p, π q)

/-- The geometric sum with one quotient measure and one weight per Cartan. -/
def fixedTraceSum (N : P.Normalization) (C : Cartans G)
    (V : ∀ i, LeftQuotient (torus G (C.point i)) × LeftQuotient (torus G (C.point i)) → ℂ)
    (f g : SchwartzBruhat (Space G)) : ℂ :=
  ∑ i, ((weylOrder G (C.point i) : ℂ)⁻¹ * ((N.b (C.point i) : ℂ) / N.a)) *
    ∫ z, fixedCartanPair (C.point i) (torus G (C.point i)) (P.measures _ (C.regular i)).ν
      (V i) f.val g.val z ∂P.dZ (C.point i)
end

/-- The same combinations on every Cartan yield a limit of truncated
kernels and allow Fourier transformation to pass between the two tests. -/
def FixedTraceLimitStatement : Prop :=
  OrbitalBoundStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), CoherentMeasures G P.dg P.measures →
    ∀ (N : P.Normalization) (C : Cartans G) (A : Subgroup (rationalPoints G))
      (hA : ∀ a : A, ∀ X : Space G, a.val • X = X) (m : OrbitMeasure P.dg.val A)
      {I : ℕ → Type v} [∀ n, Fintype (I n)] (c : ∀ n, I n → ℂ)
      (U : ∀ n, I n → Set (LeftQuotient A)) (b : ∀ n, I n → C_c(rationalPoints G, ℝ)),
    (∀ n j, IsCompact (U n j) ∧ IsOpen (U n j) ∧ IsCutoffLift A m.dh (U n j) (b n j)) →
    ∀ V : ∀ i, LeftQuotient (torus G (C.point i)) × LeftQuotient (torus G (C.point i)) → ℂ,
    (∀ i, AgreesOnShortPairs P (C.point i) (C.regular i) (V i) c b) →
    ∀ f g : SchwartzBruhat (Space G),
    (∀ i, let x := C.point i
          let ν := (P.measures x (C.regular i)).ν
          (∀ z : Cartan G x, Regular G z.val →
            Integrable (fixedOrbitPair (torus G x) (V i) f.val g.val z.val) (ν.prod ν)) ∧
          Integrable (fixedCartanPair x (torus G x) ν (V i) f.val g.val) (P.dZ x)) ∧
    Tendsto (fun n => ∑ j, c n j * truncatedKernel P A hA m.ν (U n j) f g)
      atTop (𝓝 (fixedTraceSum P N C V f g)) ∧
    fixedTraceSum P N C V f (P.hat g) = fixedTraceSum P N C V (P.hat f) g

end Langlands.Endoscopy.LieTrace
