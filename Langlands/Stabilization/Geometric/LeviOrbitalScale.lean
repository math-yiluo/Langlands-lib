import Langlands.Stabilization.Geometric.ParabolicSingleOrbit
import Langlands.Stabilization.Geometric.LeviConstantHecke
import Langlands.Stabilization.Geometric.LeviBasisRatio
import Langlands.Stabilization.Geometric.UnipotentHeckeEvaluation

/-! # Scale of an induced orbital basis vector -/

noncomputable section
open Langlands.Global Langlands.HaarModulus MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction OrbitalLift
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel
  ParabolicFactors.compactU

namespace LeviInduction.Integration
variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration)

/-- Lifts of two basis orbits such that the radical translate at the
source lift lies almost everywhere in the conjugacy class of the target lift. -/
def OrbitMatch (b : I.M.ζ.OrbitalClass I.M.V) (c : A.ζ.OrbitalClass A.V)
    (i : I.M.G.Index) (x : I.sourceAt i) (y : I.targetAt i) : Prop :=
  (⟨I.M.G.indices I.M.V i,x.val⟩ : I.M.G.Points I.M.V) ∈ b.val ∧
  (⟨A.G.indices A.V (I.embedding.index i),y.val⟩ : A.G.Points A.V) ∈ c.val ∧
  ∀ᵐ u : (D.R i).radicalGroup A.Z A.V ∂D.du i, IsConj y ((inclusion i x).val * u.val)

/-- Measure and basis comparison at a pair of lifts. The radical modulus
is evaluated on the full Levi in the target height domain. -/
def OrbitScale (h : UnipotentRadicalCellsStatement.{u}) (b : I.M.ζ.OrbitalClass I.M.V)
    (c : A.ζ.OrbitalClass A.V) (i : I.M.G.Index) (x : I.sourceAt i) (y : I.targetAt i)
    (k : ℂ) : Prop :=
  let T := D.factors i h
  let δ := restrictCharacter T.U T.M T.decomp.levi_le_normalizer
  ∃ (m : QuotientMeasure x) (n : QuotientMeasure y) (α β : ℂˣ) (a : ℝ≥0),
    I.M.D.OrbitalRatio b m α ∧ A.D.OrbitalRatio c n β ∧ a ≠ 0 ∧
    parabolicMeasure (m.onLevi (inclusion i)) (D.du i) (D.dk i) = (a : ℝ≥0∞) • n.image ∧
    (α : ℂ) * k = ((NNReal.sqrt (δ (inclusion i x) : ℝ≥0) : ℝ) : ℂ) *
      ((a : ℝ) : ℂ) * (β : ℂ)

end LeviInduction.Integration

/-- A single matched pair determines the unique coefficient of induction
on these basis vectors. The same coefficient is obtained at any other
matched pair over the chosen components. -/
def LeviOrbitalScaleStatement : Prop :=
  ConjugacyMeasureStatement.{u} → ParabolicConjugacyMeasureStatement.{u} →
  ParabolicSingleOrbitStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (s : Set I.M.G.Index) (C : A.T.space →ₗ[ℂ] I.M.T.space), D.RepresentsOn h s C →
    I.M.T.ApproximatesSmooth →
    (∀ f : I.M.T.space, SmoothOnDomain I.M.Z I.M.V f.val ∧ CompactSupportMod I.M.Z I.M.V f.val) →
    ∀ (b : I.M.ζ.OrbitalClass I.M.V) (c : A.ζ.OrbitalClass A.V),
    I.M.D.HasOrbitalIntegral b → A.D.HasOrbitalIntegral c →
    (∃ i ∈ s, ∃ x y, D.OrbitMatch b c i x y) →
    ∃! k : ℂ, k ≠ 0 ∧
      (∀ f, I.M.D.invariant (I.M.D.orbital b) (C f) = k * A.D.invariant (A.D.orbital c) f) ∧
      ∀ i ∈ s, ∀ x y, D.OrbitMatch b c i x y → ∀ l, D.OrbitScale h b c i x y l ↔ l = k

end Langlands.Stabilization.Geometric
