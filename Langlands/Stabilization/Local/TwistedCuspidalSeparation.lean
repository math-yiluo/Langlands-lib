import Langlands.Stabilization.Local.TwistedStableComparison

/-! # The cuspidal separation premise of stable compact comparison -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open GMFamily Spectral Chamber Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}

/-- Compact stable test classes expressed on the lower chart. -/
def lowerInclusion (O : LowerChart Y) (e : O.compact.Q ≃ₗ[ℂ] Y.tests.Q) :
    Y.tests.Q →ₗ[ℂ] O.almost.Q :=
  O.ofCompact.comp e.symm.toLinearMap

/-- The functionals accounted for by induction through proper constant terms. -/
def fromConstantTerms (O : LowerChart Y) (e : O.compact.Q ≃ₗ[ℂ] Y.tests.Q)
    {R : Type} {C : R → Type} [∀ r, AddCommGroup (C r)] [∀ r, Module ℂ (C r)]
    (cst : ∀ r, O.almost.Q →ₗ[ℂ] C r) : Set (Dist Y.tests) :=
  {d | ∃ r, ∃ u : Module.Dual ℂ (C r), d = u.comp ((cst r).comp (lowerInclusion O e))}

def TwistedCuspidalSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
    {N : Type} {B : CentralTower Y N} (P : BottomAverage B)
    (O : LowerChart Y) (_h : P.Realizes O)
    (e : O.compact.Q ≃ₗ[ℂ] Y.tests.Q)
    (_he : ∀ f, e (O.compact.classOf f) = Y.tests.classOf (P.proj f))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} (Λ : AddSubgroup a)
    {Rep : Type} (tr : Rep → O.almost.Q →ₗ[ℂ] (Torus Λ → ℂ))
    {R : Type} {C : R → Type} [∀ r, AddCommGroup (C r)] [∀ r, Module ℂ (C r)]
    (cst : ∀ r, O.almost.Q →ₗ[ℂ] C r),
    let j := lowerInclusion O e
    let χ : Rep → Dist Y.tests := fun ρ =>
      (LinearMap.proj (point Λ 0)).comp ((tr ρ).comp j)
    let sep := ∀ y, (∀ r, cst r (O.ofCompact y) = 0) →
      (∀ ρ, tr ρ (O.ofCompact y) (point Λ 0) = 0) → O.ofCompact y = 0
    (sep ↔ ∀ W : Submodule ℂ Y.tests.Q, FiniteDimensional ℂ W →
      (∀ y ∈ W, ∀ r, cst r (j y) = 0) →
      Submodule.span ℂ (Set.range fun ρ => (χ ρ).comp W.subtype) = ⊤) ∧
    ∀ V : Set (Dist Y.tests),
      (∀ x : Y.tests.Q, (∀ d ∈ V, d x = 0) → ∀ p, Y.tests.eval p x = 0) →
      V ⊆ Submodule.span ℂ (Set.range χ ∪ fromConstantTerms O e cst) → sep

end Langlands.Stabilization.Local.Twisted
