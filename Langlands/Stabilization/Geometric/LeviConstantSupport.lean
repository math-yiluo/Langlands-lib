import Langlands.Stabilization.Geometric.LeviParabolicFactors

/-! # Convergence and support of the normalized Levi constant term -/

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

/-- The test in the double integral, before the modulus factor. -/
def LeviInduction.Integration.kernel {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} (D : I.Integration)
    (i : I.M.G.Index) (f : A.T.space) (a : I.sourceAt i)
    (q : (D.R i).radicalGroup A.Z A.V × D.K i) : ℂ :=
  f.val ⟨A.G.indices A.V (I.embedding.index i),
    q.2.val⁻¹ * ((Integration.inclusion i a).val * q.1.val) * q.2.val⟩

/-- A single compact radical bound works for the whole source component.
The resulting normalized integral is continuous, has the Levi central law
and has compact support modulo the common torus. -/
def LeviConstantSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (i : I.M.G.Index)
    (h : UnipotentRadicalCellsStatement.{u}) (f : A.T.space),
    SmoothOnDomain A.Z A.V f.val → CompactSupportMod A.Z A.V f.val →
    (∃ B : Set ((D.R i).radicalGroup A.Z A.V), IsCompact B ∧
      ∀ a q, D.kernel i f a q ≠ 0 → q.1 ∈ B) ∧
    (∀ a, Integrable (D.kernel i f a) ((D.du i).prod (D.dk i))) ∧
    Continuous (D.value i h f) ∧
    (∀ (z : I.M.Z.Points I.M.V) (a : I.sourceAt i),
      D.value i h f (⟨_,I.M.T.center_mem (I.M.G.indices I.M.V i) z⟩ * a) =
        (I.M.ζ.onPlaces I.M.V z : ℂ)⁻¹ * D.value i h f a) ∧
    ∃ C : Set (I.sourceAt i), IsCompact C ∧ ∀ a ∈ closure (Function.support (D.value i h f)),
      ∃ x ∈ C, ∃ z : I.M.Z.Points I.M.V, a.val = I.M.Z.embedAt I.M.V (I.M.G.indices I.M.V i) z * x.val

end Langlands.Stabilization.Geometric
