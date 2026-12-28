import Langlands.Stabilization.Geometric.LeviConstantHecke

/-! # Support of constant terms over the inducing orbits -/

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

/-- The point of the ambient height domain in the constant term integral. -/
def LeviInduction.Integration.kernelPoint {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} (D : I.Integration)
    (i : I.M.G.Index) (a : I.sourceAt i) (u : (D.R i).radicalGroup A.Z A.V)
    (k : D.K i) : A.Z.Domain A.V :=
  ⟨A.G.indices A.V (I.embedding.index i),
    k.val⁻¹ * ((Integration.inclusion i a).val * u.val) * k.val⟩

/-- Every point in the support of a represented constant term lifts to
an actual support point of the test. This also applies to the inducing
orbits of every nonvanishing invariant basis pullback. -/
def LeviConstantIncidenceStatement : Prop :=
  LeviConstantSupportStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (s : Set I.M.G.Index) (C : A.T.space →ₗ[ℂ] I.M.T.space), D.RepresentsOn h s C →
    (∀ (f : A.T.space), SmoothOnDomain A.Z A.V f.val → CompactSupportMod A.Z A.V f.val →
      (∀ x ∈ I.M.T.support (C f), x.1 ∈ I.M.G.indices I.M.V '' s) ∧
      ∀ i ∈ s, ∃ B : Set ((D.R i).radicalGroup A.Z A.V), IsCompact B ∧
        ∀ a : I.sourceAt i, (⟨I.M.G.indices I.M.V i,a.val⟩ : I.M.G.Points I.M.V) ∈
          I.M.T.support (C f) → ∃ u ∈ B, ∃ k : D.K i,
            forgetHeight A.Z A.V (D.kernelPoint i a u k) ∈ A.T.support f) ∧
    ∀ e : I.M.D.Γ, ∃ S : Set (Set (I.M.G.Points I.M.V)), S.Finite ∧
      (∀ c ∈ S, I.M.Z.HasSemisimpleClass (I.M.Z.domain I.M.V) c (I.M.D.semisimple e).val) ∧
      (∀ c, I.M.D.orbital c = e → S = {c.val}) ∧
      ∀ (f : A.T.space), SmoothOnDomain A.Z A.V f.val → CompactSupportMod A.Z A.V f.val →
        I.M.D.invariant e (C f) ≠ 0 →
          ∃ c ∈ S, ∃ i ∈ s, ∃ a : I.sourceAt i,
            (⟨I.M.G.indices I.M.V i,a.val⟩ : I.M.G.Points I.M.V) ∈ c ∧
            ∃ u, ∃ k, forgetHeight A.Z A.V (D.kernelPoint i a u k) ∈ A.T.support f

end Langlands.Stabilization.Geometric
