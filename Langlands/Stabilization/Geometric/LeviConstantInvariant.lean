import Langlands.Stabilization.Geometric.ParabolicDistribution
import Langlands.Stabilization.Geometric.LeviConstantSupport

/-! # Conjugation invariance of the constant term pairing -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

/-- Finite type under conjugation by the entire compact averaging group. -/
def ParabolicFactors.FiniteConjugates {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] (T : ParabolicFactors G) (f : G → ℂ) : Prop :=
  (Submodule.span ℂ (Set.range fun k : T.K => fun x : G => f (k.val⁻¹ * x * k.val))).FG

/-- For a conjugation invariant form on a source space containing the
compact family of slices, the constant term belongs to that space and
pairing with it is invariant on conjugate tests of finite compact type. -/
def LeviConstantInvariantStatement : Prop :=
  ParabolicDistributionStatement.{u,u} → LeviConstantSupportStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (i : I.M.G.Index)
    (h : UnipotentRadicalCellsStatement.{u}) (S : Submodule ℂ (I.sourceAt i → ℂ)) (d : S →ₗ[ℂ] ℂ),
    (∀ (y : I.sourceAt i) (b : S), ∃ b' : S,
      (∀ x, b'.val x = b.val (y⁻¹ * x * y)) ∧ d b' = d b) →
    let T := D.factors i h
    let F₀ := fun (f : A.T.space) (x : I.targetAt i) =>
      f.val ⟨A.G.indices A.V (I.embedding.index i),x⟩
    let good := fun f : A.T.space => SmoothOnDomain A.Z A.V f.val ∧ CompactSupportMod A.Z A.V f.val ∧
      T.FiniteConjugates (F₀ f) ∧ ∀ k : D.K i,
        (fun x => T.normalizedSlice (F₀ f) k.val (Integration.inclusion i x)) ∈ S
    (∀ f, good f → D.value i h f ∈ S) ∧
    ∀ f f', good f → good f' → ∀ g : I.targetAt i,
      (∀ x, F₀ f' x = F₀ f (g⁻¹ * x * g)) →
      ∀ b b' : S, b.val = D.value i h f → b'.val = D.value i h f' → d b' = d b

end Langlands.Stabilization.Geometric
