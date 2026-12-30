import Langlands.Stabilization.Local.Weighted.CoverOrbitalStatement
import Langlands.Stabilization.Local.Weighted.SourceExtension

/-! # Passage through the covering on supported orbital classes -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F}

/-- The regular points, lifted conjugates and local measure comparisons
on the two open sets of the covering chart. -/
structure RegularPassage (C : CentralCoverChart G S) : Prop where
  normal : C.fullImage.Normal
  invariant : ∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs
  project : ∀ a : Regular S.α, a.val ∈ C.upstairs → ∃ p : Regular G.α,
    C.Z ≤ torus G p ∧ p.val = C.proj a.val ∧
    sqrtDiscriminant S.α a.val = sqrtDiscriminant G.α p.val ∧
    ∀ u, C.Transport p a u (fun x => C.proj x * u)
  lift : ∀ p : Regular G.α, p.val ∈ C.downstairs → C.Z ≤ torus G p ∧
    ∃ (z : C.Z) (a : Regular S.α) (b : rationalPoints G.G → Regular S.α),
      a.val ∈ C.upstairs ∧ p.val = z.val * C.proj a.val ∧
      ∀ u, (b u).val ∈ C.upstairs ∧ C.proj (b u).val = u⁻¹ * C.proj a.val * u ∧
        sqrtDiscriminant S.α (b u).val = sqrtDiscriminant G.α p.val ∧
        C.Transport p (b u) u (fun x => u * C.proj x)

variable (X : SourceSpace F) (V : Set (rationalPoints X.G))

/-- The subspace of the ambient orbital quotient represented by compact tests in `V`. -/
def classes : Submodule ℂ X.tests.Q :=
  LinearMap.range (X.tests.classOf.comp (coverTests V).subtype)

def toClasses : coverTests V →ₗ[ℂ] classes X V :=
  (X.tests.classOf.comp (coverTests V).subtype).rangeRestrict

/-- Almost compact tests vanishing off `V`. -/
def acTests : Submodule ℂ (twistedHeight X.α).ac where
  carrier := {f | ∀ g, g ∉ V → f.val g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg x hx
    change f.val x + g.val x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • f.val x = 0
    rw [hf x hx, smul_zero]

/-- The corresponding subspace of the almost compact orbital quotient. -/
def acClasses : Submodule ℂ (sourceChart X).almost.Q :=
  LinearMap.range ((sourceChart X).almost.classOf.comp (acTests X V).subtype)

def toAC : acTests X V →ₗ[ℂ] acClasses X V :=
  ((sourceChart X).almost.classOf.comp (acTests X V).subtype).rangeRestrict

end CentralCoverChart

open CentralCoverChart

/-- The two quotient maps of MW III.3.1. One map works for every system
of representatives in the averaging formula. -/
def CoverClassesLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S), C.RegularPassage → (∃ U, C.Representatives U) →
    (∃! P : classes G C.downstairs →ₗ[ℂ] classes S C.upstairs,
      ∀ U, C.Representatives U → ∀ (f : coverTests C.downstairs) (φ : coverTests C.upstairs),
        (∀ x, φ.val x = C.average U f.val x) →
        P (toClasses G C.downstairs f) = toClasses S C.upstairs φ) ∧
    (∃! R : classes S C.upstairs →ₗ[ℂ] acClasses G C.downstairs,
      ∀ (φ : coverTests C.upstairs) (f : acTests G C.downstairs),
        (∀ z : C.Z, ∀ x ∈ C.upstairs, f.val.val (z.val * C.proj x) = φ.val x) →
        R (toClasses S C.upstairs φ) = toAC G C.downstairs f)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.RegularPassage
#check Langlands.Stabilization.Local.Weighted.CoverClassesLaws

end Langlands.Stabilization.Local.Weighted
