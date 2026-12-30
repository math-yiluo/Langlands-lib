import Langlands.Stabilization.Geometric.LeviRegularMatch
import Langlands.Stabilization.Geometric.LeviOrbitFactors
import Langlands.Stabilization.Geometric.LeviStableFibres

/-! # Local orbit counts and measured comparison of stable sums -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction LeviInduction.Integration RegularOrbit
attribute [local instance] partTopology GlobalCentralTorus.domain_group

/-- Equality of the numbers of distinct ordinary projections at each place. -/
def LeviInduction.EqualOrbitCounts {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} (I : LeviInduction A)
    (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V) : Prop :=
  ∀ w : I.M.V, (factors δ w).card = (factors ε ⟨w.val, I.places ▸ w.property⟩).card

/-- Measure comparison using the actual image of the given Levi lift. -/
def LeviInduction.Integration.LiftScale {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} (D : I.Integration)
    (h : UnipotentRadicalCellsStatement.{u}) (b : I.M.ζ.OrbitalClass I.M.V)
    (ε : A.ζ.RegularStableClass A.V) (i : I.M.G.Index) (x : I.sourceAt i) (l : ℂ) : Prop :=
  ∃ d : ↥ε.orbits, D.OrbitMatch b d.val i x (inclusion i x).val ∧
    D.OrbitScale h b d.val i x (inclusion i x).val l

/-- A single lift per source orbit suffices to check the common scalar.
Coverage is equivalent to equality of the local counts. On a detecting
family these two conditions suffice for passage to stable tests. -/
def LeviRegularComparisonStatement : Prop :=
  LeviStableImageStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviOrbitSeparationStatement.{u} → RationalRadicalConjugationStatement.{u} →
  StronglyRegularRadicalStatement.{u} → LeviRegularMatchStatement.{u,v,w,r} →
  LeviOrbitFactorsStatement.{u} →
  ConjugacyMeasureStatement.{u} → ParabolicConjugacyMeasureStatement.{u} →
  ParabolicSingleOrbitStatement.{u} → LeviOrbitalScaleStatement.{u,v,w,r} →
  LeviStableFibresStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (C : A.T.space →ₗ[ℂ] I.M.T.space), D.RepresentsOn h Set.univ C →
    I.AdjointIdentity C → I.M.T.ApproximatesSmooth →
    (∀ f : I.M.T.space, SmoothOnDomain I.M.Z I.M.V f.val ∧ CompactSupportMod I.M.Z I.M.V f.val) →
    I.M.D.RegularNormalization → A.D.RegularNormalization →
    (∀ (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
      I.MeetsAmbient δ ε →
      (∀ b : ↥δ.orbits, ∃! k : ℂ, k ≠ 0 ∧ ∀ i x, I.LiftAt b.val i x →
        ∀ l, D.LiftScale h b.val ε i x l ↔ l = k) ∧
      ∀ l : ℂ, (∀ f g, I.constantTerm f g →
        I.M.D.regularStableSum δ g = l * A.D.regularStableSum ε f) ↔
        I.EqualOrbitCounts δ ε ∧ ∀ b : ↥δ.orbits, ∃ i x, I.LiftAt b.val i x ∧
          D.LiftScale h b.val ε i x l) ∧
    ∀ R : Set (I.M.ζ.RegularStableClass I.M.V),
      (∀ g, (∀ δ ∈ R, I.M.D.regularStableSum δ g = 0) → g ∈ I.M.D.stablyNull) →
      (∀ δ ∈ R, ∃ ε l, I.MeetsAmbient δ ε ∧ I.EqualOrbitCounts δ ε ∧
        ∀ b : ↥δ.orbits, ∃ i x, I.LiftAt b.val i x ∧ D.LiftScale h b.val ε i x l) →
      ∀ p, I.StableRestriction p ↔ I.SupportedAt p

end Langlands.Stabilization.Geometric
