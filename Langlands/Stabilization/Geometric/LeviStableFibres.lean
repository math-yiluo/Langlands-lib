import Langlands.Stabilization.Geometric.LeviOrbitalScale
import Langlands.Stabilization.Geometric.LeviConstantPlaces
import Langlands.Stabilization.Geometric.UnipotentFlagStability
import Langlands.Stabilization.Geometric.OrbitalNormalizations

/-! # Measure comparison on the fibres of induction of regular orbits -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group

/-- Total coefficient contributed by all source orbits mapping to one target. -/
def orbitalFibreSum {B C : Type u} [Fintype B] (φ : B → C) (k : B → ℂ) (c : C) : ℂ :=
  ∑ b with φ b = c, k b

/-- A measure comparison for each source orbit, allowing several source
orbits to induce the same target orbit. -/
def LeviInduction.Integration.MeasuredFibres {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} (D : I.Integration)
    (h : UnipotentRadicalCellsStatement.{u}) (s : Set I.M.G.Index)
    (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V)
    (φ : ↥δ.orbits → ↥ε.orbits) (k : ↥δ.orbits → ℂ) : Prop :=
  ∀ b, ∃ i ∈ s, ∃ x y, D.OrbitMatch b.val (φ b).val i x y ∧
    D.OrbitScale h b.val (φ b).val i x y (k b)

/-- The induced regular sum is proportional to the target stable sum
precisely when the total measured factors on its fibres coincide. Such
comparisons on a detecting family give stable restriction as soon as
unipotent induction has the required support. -/
def LeviStableFibresStatement : Prop :=
  ConjugacyMeasureStatement.{u} → ParabolicConjugacyMeasureStatement.{u} →
  ParabolicSingleOrbitStatement.{u} → LeviOrbitalScaleStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (s : Set I.M.G.Index) (C : A.T.space →ₗ[ℂ] I.M.T.space), D.RepresentsOn h s C →
    I.AdjointIdentity C → I.M.T.ApproximatesSmooth →
    (∀ f : I.M.T.space, SmoothOnDomain I.M.Z I.M.V f.val ∧ CompactSupportMod I.M.Z I.M.V f.val) →
    I.M.D.RegularNormalization → A.D.RegularNormalization →
    (∀ ε : A.ζ.RegularStableClass A.V,
      LinearIndependent ℂ (fun c : ↥ε.orbits => A.D.invariant (A.D.orbital c.val))) ∧
    (∀ (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
      (∀ b : ↥δ.orbits, ∃ c : ↥ε.orbits, ∃ i ∈ s, ∃ x y, D.OrbitMatch b.val c.val i x y) →
      ∃! φ : ↥δ.orbits → ↥ε.orbits, ∀ b, ∃ i ∈ s, ∃ x y,
        D.OrbitMatch b.val (φ b).val i x y) ∧
    (∀ (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V)
      (φ : ↥δ.orbits → ↥ε.orbits),
      ((∀ b, ∃ i ∈ s, ∃ x y, D.OrbitMatch b.val (φ b).val i x y) →
        ∃! k, D.MeasuredFibres h s δ ε φ k) ∧
      ∀ k, D.MeasuredFibres h s δ ε φ k →
        (∀ b, k b ≠ 0) ∧
        (∀ f g, I.constantTerm f g → I.M.D.regularStableSum δ g =
          ∑ c : ↥ε.orbits, orbitalFibreSum φ k c * A.D.invariant (A.D.orbital c.val) f) ∧
        (∀ l : ℂ, (∀ f g, I.constantTerm f g →
          I.M.D.regularStableSum δ g = l * A.D.regularStableSum ε f) ↔
          ∀ c, orbitalFibreSum φ k c = l) ∧
        (Function.Injective φ → ∀ l : ℂ, (∀ f g, I.constantTerm f g →
          I.M.D.regularStableSum δ g = l * A.D.regularStableSum ε f) ↔
          Function.Surjective φ ∧ ∀ b, k b = l)) ∧
    ∀ R : Set (I.M.ζ.RegularStableClass I.M.V),
      (∀ g, (∀ δ ∈ R, I.M.D.regularStableSum δ g = 0) → g ∈ I.M.D.stablyNull) →
      (∀ δ ∈ R, ∃ ε φ k l, D.MeasuredFibres h s δ ε φ k ∧ ∀ c, orbitalFibreSum φ k c = l) →
      ∀ p, I.StableRestriction p ↔ I.SupportedAt p

end Langlands.Stabilization.Geometric
