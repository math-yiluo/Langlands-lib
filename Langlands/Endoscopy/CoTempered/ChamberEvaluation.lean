import Langlands.Endoscopy.CoTempered.CompactIntegral
import Langlands.Endoscopy.CoTempered.RadicalCoordinates
import Langlands.Endoscopy.CoTempered.WeylSeries

/-! # Identity tests for the standard-module comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open MeasureTheory GenericIntertwining Parameter Parameter.LocalKind
open HarmonicAnalysis.SmoothWeakIntegral
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g r m n

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}

set_option maxHeartbeats 1000000 in
/-- One inducing embedding, tested at the two identities, and the two
individual weak integrals on the maximal radical at the identity of `G`. -/
structure ChamberAtOne (R : Reflection O) [MeasurableSpace N] (μN : Measure N)
    {F : Fiber.{g,r} G} (B : F.Bottom) (a b : ℂ) where
  π : SmoothRep.{0,g,m} ℂ L
  σ : SmoothRep.{0,g,n} ℂ R.fine.M
  j : π.representation.IntertwiningMap (R.fine.inside σ).representation
  injective : Function.Injective j
  source : F.I.act.Equiv ((Reflection.outer O).ind π.representation)
  target : F.wI.act.Equiv ((Reflection.outer O).ind (R.onOuter.act π.representation))
  source₀ : F.left.P₀.act.Equiv (R.inner.ind σ.representation)
  target₀ : F.right.P₀.act.Equiv (R.inner.ind (R.onInner.act σ.representation))
  left : ∀ f, (source₀ (F.left.includeImage f)).1.1 1 = (j ((source f).1.1 1)).1.1 1
  right : ∀ f, (target₀ (F.right.includeImage f)).1.1 1 = (j ((target f).1.1 1)).1.1 1
  maximal : ∀ f, HasIntegral π.representation μN
    (fun u : N => (source f).1.1 (R.w⁻¹ * u.val)) (a⁻¹ • (target (F.maximal f)).1.1 1)
  refined : ∀ f, HasIntegral σ.representation μN
    (fun u : N => (source₀ f).1.1 (R.w⁻¹ * u.val)) (b⁻¹ • (target₀ (B f)).1.1 1)
end

/-- Build the two integral models at a nonsingular point and the full raw
line with the same representative for both normalization factors. -/
def ChamberEvaluationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
    (R : Reflection O) [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain] (μN : Measure N),
    (∀ {F : Fiber.{g,r} G} (B : F.Bottom) (a b : ℂ), a ≠ 0 → b ≠ 0 →
      ChamberAtOne.{g,r,m,n} R μN B a b →
      Nonempty (ChamberModels.{g,r,m,n} R (R.maximalMeasure μN) (R.refinedMeasure μN) B a b)) ∧
    ∀ [μN.IsHaarMeasure] {K : OpenSubgroup G} (D : CompactDiagram.{g,r} K)
      (B : ∀ s, (D.fiber s).Bottom) (X : StarFactors.{u})
      (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
      {d : ℕ} (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
      (I : G → InversionFields X.ψF),
      let a := X.maximalMultiplier μ T (I R.w)
      let b := X.refinedMultiplier μ T (I R.w)
      D.left.P₀.D.M = R.fine.M → IsClosed (R.fine.M : Set G) →
      D.I.ClearedValues D.wI D.maximal → D.left.P₀.ClearedValues D.right.P₀ B →
      ∀ U : Set ℂ, IsOpen U → U.Nonempty →
      (∀ s ∈ U, a s ≠ 0 → b s ≠ 0 → Nonempty (ChamberAtOne.{g,r,m,n} R μN (B s) (a s) (b s))) →
      ∃ w₀ : D.left.P₀.model.Lift, w₀.rep = R.w ∧
        Nonempty (IntegralLine.{g,r,m,n} R D.charts B a b)

end Langlands.Endoscopy.CoTempered.MainDiagram
