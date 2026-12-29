import Langlands.Stabilization.Geometric.LeviConstantIncidence
import Langlands.Stabilization.Geometric.UnipotentRadicalProduct

/-! # Unipotent support of induction on the full identity part -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group

/-- Induction on the full unipotent basis has finite orbital support over
one ambient identity class. Every nonzero evaluation can be witnessed on
a radical translate of a locally unipotent point in the Levi support. -/
def LeviUnipotentSupportStatement : Prop :=
  UnipotentRadicalProductStatement.{u} → LeviConstantSupportStatement.{u,v,w,r} →
  LeviConstantIncidenceStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration),
    let j := I.M.G.indices I.M.V
    let l := fun i => A.G.indices A.V (I.embedding.index i)
    let unip := fun i (a : I.sourceAt i) => ∀ v : I.M.V,
      ((I.M.G.localGroup v.val).component (j i v)).Unipotent (a.val v)
    (∀ i a, unip i a → ∀ u k, ∀ v : A.V,
      ((A.G.localGroup v.val).component (l i v)).Unipotent ((D.kernelPoint i a u k).2.val v)) ∧
    ∀ (h : UnipotentRadicalCellsStatement.{u}) (s : Set I.M.G.Index)
      (C : A.T.space →ₗ[ℂ] I.M.T.space), D.RepresentsOn h s C →
      A.G.UnipotentRepresentatives A.V →
      (∀ f : A.T.space, SmoothOnDomain A.Z A.V f.val ∧ CompactSupportMod A.Z A.V f.val) →
      ∀ e ∈ I.M.D.Γunip, ∃ i : I.M.G.Index,
        (I.M.D.semisimple e).val = I.M.Z.orbit (I.M.Z.domain I.M.V) (j i) 1 ∧
        ∃ δ : A.ζ.SS A.V, δ.val = A.Z.orbit (A.Z.domain A.V) (l i) 1 ∧
          A.T.SupportedOver ((I.M.D.invariant e).comp C) δ ∧
          ∀ f, I.M.D.invariant e (C f) ≠ 0 → i ∈ s ∧ ∃ a : I.sourceAt i,
            unip i a ∧ (⟨j i,a.val⟩ : I.M.G.Points I.M.V) ∈ I.M.T.support (C f) ∧
            ∃ u k, forgetHeight A.Z A.V (D.kernelPoint i a u k) ∈ A.T.support f

end Langlands.Stabilization.Geometric
