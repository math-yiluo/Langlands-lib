import Langlands.Endoscopy.CoTempered.CompactCoefficients
import Langlands.Endoscopy.CoTempered.ChamberNormalization
import Langlands.Endoscopy.CoTempered.ClassicalDiagram

/-! # From separately normalized integrals to the common line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology MeasureTheory GenericIntertwining Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe u g r m n

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}

/-- At a point of convergence the two operators are separately normalized
in their inducing models. Only the inclusions are required to match. -/
structure ChamberModels (R : Reflection O) [MeasurableSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] (ν : Measure R.maximalDomain) (ν₀ : Measure R.refinedDomain)
    {F : Fiber.{g,r} G} (B : F.Bottom) (a b : ℂ) where
  π : SmoothRep.{0,g,m} ℂ L
  σ : SmoothRep.{0,g,n} ℂ R.fine.M
  i : R.Inclusions π σ
  source : F.I.act.Equiv ((Reflection.outer O).ind π.representation)
  target : F.wI.act.Equiv ((Reflection.outer O).ind (R.onOuter.act π.representation))
  source₀ : F.left.P₀.act.Equiv (R.inner.ind σ.representation)
  target₀ : F.right.P₀.act.Equiv (R.inner.ind (R.onInner.act σ.representation))
  include_left : ∀ f, source₀ (F.left.includeImage f) = i.left (source f)
  include_right : ∀ f, target₀ (F.right.includeImage f) = i.right (target f)
  maximal : ∃ J, R.onOuter.Realizes π.representation ν J ∧
    ∀ f, target (F.maximal f) = a • J (source f)
  refined : ∃ J₀, R.onInner.Realizes σ.representation ν₀ J₀ ∧
    ∀ f, target₀ (B f) = b • J₀ (source₀ f)
end

/-- Supply the integral line of the classical diagram from two identities
on an open set and cleared point evaluations in the compact picture. -/
def CompactIntegralStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} (D : CompactDiagram.{g,r} K)
    (B : ∀ s, (D.fiber s).Bottom) (X : StarFactors.{u})
    (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
    {d : ℕ} (T : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
    (I : InversionFields X.ψF),
    let a := X.maximalMultiplier μ T I
    let b := X.refinedMultiplier μ T I
    let J := fun s => Raw.unscale (B s) (a s) (b s)
    D.I.ClearedValues D.wI D.maximal → D.left.P₀.ClearedValues D.right.P₀ B →
    ∀ {P L N : Subgroup G} {O : OuterParabolic P L N} (R : Reflection O),
    IsClosed (R.fine.M : Set G) →
    ∀ [MeasurableSpace N] [BorelSpace N]
      [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
      [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
      (μN : Measure N) [μN.IsHaarMeasure]
      (ν : Measure R.maximalDomain) (ν₀ : Measure R.refinedDomain) (lift : N → R.fine.N),
      (∀ n, R.Same n (lift n)) →
      MeasurePreserving (fun n : N => Quotient.mk _ n) μN ν →
      MeasurePreserving (fun n => Quotient.mk _ (lift n)) μN ν₀ →
      ∀ A : Set ℂ, IsOpen A → A.Nonempty →
      (∀ s ∈ A, Nonempty (ChamberModels.{g,r,m,n} R ν ν₀ (B s) (a s) (b s))) →
      (∀ z ∈ A, ∀ᶠ s in 𝓝[≠] z, Nonempty ((J s).Convergent.{g,r,m,n} R ν ν₀)) ∧
      Nonempty (IntegralLine.{g,r,m,n} R D.charts B a b)

end Langlands.Endoscopy.CoTempered.MainDiagram
