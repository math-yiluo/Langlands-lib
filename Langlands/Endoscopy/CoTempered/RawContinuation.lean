import Langlands.Endoscopy.CoTempered.RawIntegral
import Langlands.Endoscopy.CoTempered.DiagramSpecialization
import Mathlib.Analysis.Meromorphic.Order

/-! # Continuation of the raw comparison from convergent integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology GenericIntertwining MeasureTheory

universe g r v v₀

variable {G : Type g} [Group G] [TopologicalSpace G]

/-- The two operators in the section models of one fiber. -/
structure Raw [IsTopologicalGroup G] (F : Fiber.{g,r} G) where
  J : F.I.act.IntertwiningMap F.wI.act
  J₀ : F.Bottom

namespace Raw
section
variable [IsTopologicalGroup G] {F : Fiber.{g,r} G} (K : Raw F)

def Multiplied (B : F.Bottom) (a b : ℂ) : Prop :=
  (∀ f, F.maximal f = a • K.J f) ∧ ∀ f, B f = b • K.J₀ f
end

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M N : Subgroup G} {D : OuterParabolic P M N}

/-- The two separate integral conditions, with changes of inducing models
for the four section spaces and the corresponding maps of the image. -/
structure Convergent {F : Fiber.{g,r} G} (K : Raw F) (R : Reflection D)
    [MeasurableSpace R.maximalDomain] [MeasurableSpace R.refinedDomain]
    (ν : Measure R.maximalDomain) (ν₀ : Measure R.refinedDomain) where
  π : SmoothRep.{0,g,v} ℂ M
  σ : SmoothRep.{0,g,v₀} ℂ R.fine.M
  i : R.Inclusions π σ
  source : F.I.act.Equiv ((Reflection.outer D).ind π.representation)
  target : F.wI.act.Equiv ((Reflection.outer D).ind (R.onOuter.act π.representation))
  source₀ : F.left.P₀.act.Equiv (R.inner.ind σ.representation)
  target₀ : F.right.P₀.act.Equiv (R.inner.ind (R.onInner.act σ.representation))
  include_left : ∀ f, source₀ (F.left.includeImage f) = i.left (source f)
  include_right : ∀ f, target₀ (F.right.includeImage f) = i.right (target f)
  maximal : R.onOuter.Realizes π.representation ν
    (target.toIntertwiningMap.comp (K.J.comp source.symm.toIntertwiningMap))
  refined : R.onInner.Realizes σ.representation ν₀
    (target₀.toIntertwiningMap.comp (K.J₀.comp source₀.symm.toIntertwiningMap))

end Raw

namespace Charts
variable [IsTopologicalGroup G] {F : ℂ → Fiber.{g,r} G} (H : Charts F)
  (K : ∀ s, Raw (F s))

abbrev afterInclusion (f : (F 0).I.Sec) (l : Module.Dual ℂ (F 0).right.P₀.Sec) (s : ℂ) :=
  l (H.bottom s ((K s).J₀ ((F s).left.includeImage (H.source s f))))

abbrev beforeInclusion (f : (F 0).I.Sec) (l : Module.Dual ℂ (F 0).right.P₀.Sec) (s : ℂ) :=
  l (H.bottom s ((F s).right.includeImage ((K s).J (H.source s f))))

/-- Separate meromorphy and a common punctured neighborhood of regular values. -/
def RawRegular : Prop :=
  (∀ f l, MeromorphicOn (H.afterInclusion K f l) Set.univ ∧
    MeromorphicOn (H.beforeInclusion K f l) Set.univ) ∧
  ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ f l, ContinuousAt (H.afterInclusion K f l) s ∧
    ContinuousAt (H.beforeInclusion K f l) s

end Charts

/-- Continue from a common convergence region for the same representative and
measures to the punctured neighborhood where the normalizers are applied. -/
def RawContinuationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
    {P M N : Subgroup G} {D : OuterParabolic P M N} (R : Reflection D),
    IsClosed (R.fine.M : Set G) →
    ∀ [MeasurableSpace N] [BorelSpace N]
      [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
      [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
      (μ : Measure N) [μ.IsHaarMeasure]
      (ν : Measure R.maximalDomain) (ν₀ : Measure R.refinedDomain)
      (u₀ : N → R.fine.N),
      (∀ n, R.Same n (u₀ n)) →
      MeasurePreserving (fun n : N => Quotient.mk _ n) μ ν →
      MeasurePreserving (fun n => Quotient.mk _ (u₀ n)) μ ν₀ →
      ∀ (F : ℂ → Fiber.{g,r} G) (H : Charts F) (K : ∀ s, Raw (F s))
        (B : ∀ s, (F s).Bottom) (a b : ℂ → ℂ),
        (∃ z : ℂ, ∀ᶠ s in 𝓝[≠] z, Nonempty ((K s).Convergent.{g,r,v,v₀} R ν ν₀)) →
        H.RawRegular K →
        (∀ᶠ s in 𝓝[≠] (0 : ℂ), (K s).Multiplied (B s) (a s) (b s)) →
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).RawComparison (B s) (a s) (b s)

end Langlands.Endoscopy.CoTempered.MainDiagram
