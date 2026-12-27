import Langlands.Stabilization.Geometric.Descent.StablePeriodFibre
import Langlands.Stabilization.Geometric.Descent.StableBoundedLift
import Langlands.Stabilization.Geometric.Descent.StableQuotientWeight

/-! # The central period on one global orbit of stable unipotent labels -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod TrivialQuotient

attribute [local instance] CentralPeriod.localTopology CentralPeriod.topology
  CentralPeriod.measurable CentralPeriod.normMeasurable

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {d : B.Fibre} {p : B.Representative d}

namespace StableBase

/-- Use the global central datum in the fibre integral. -/
theorem quotient (B : StableBase A e) : CentralQuotient (q.globalKernel.embed B.i) (q.map B.i) := by
  have h := q.quotient B.i
  rw [← q.kernel_eq] at h
  exact ⟨q.globalKernel.induced, q.globalKernel.closed B.i, q.globalKernel.central B.i, h,
    (G.component B.i).reductive, (Q.component (q.index B.i)).reductive⟩

/-- The period attached to the same component as the Jordan decomposition. -/
def period (B : StableBase A e) {K : Levels (G.component B.i).G}
    (hK : HyperspecialOutside S K) (hu : χ.TrivialOnBoundedOutside S) : CentralPeriod χ S :=
  ⟨B.i, K, T.arch, hK, hu⟩

namespace Term

variable (Y : Term W p)

/-- Distinct unipotent labels under the rational points of the component scheme. -/
def indices : Finset ↥Y.slice.D.Δunip :=
  (Y.slice.compatible.globalOrbit_finite Y.slice.surjective (q.index B.i) p.image
    (q.quotientAt_eq S B.i p.s) Y.a).toFinset

theorem stable_eq (a : ↥Y.indices) : Y.slice.R.stable a.val = A.endoscopic e := by
  rw [Y.decomposition, Y.slice.R.stable_eq_iff Y.slice.compatible Y.slice.surjective]
  exact Y.slice.compatible.globalOrbit_subset_localOrbit Y.slice.surjective (q.index B.i) p.image
    (q.quotientAt_eq S B.i p.s) Y.a ((Set.Finite.mem_toFinset _).mp a.property)

def coefficient (a : ↥Y.indices) : ℂ :=
  Y.slice.C.bEll ⟨Y.l, Y.slice.descendant⟩ a.val.val

theorem inner_eq : Y.inner =
    (Nat.card (StableComponents (Q.component (q.index B.i)).reductive p.image) : ℂ)⁻¹ *
      ∑ a : ↥Y.indices, Y.coefficient a := by
  exact congrArg (fun t =>
    (Nat.card (StableComponents (Q.component (q.index B.i)).reductive p.image) : ℂ)⁻¹ * t)
    (Finset.sum_attach Y.indices
      (fun a => Y.slice.C.bEll ⟨Y.l, Y.slice.descendant⟩ a.val)).symm

/-- The contributing labels of the expansion without character on this orbit,
with their identification in the basis with character. No coefficient equality
is part of this data. -/
structure PlainOrbit (Y : Term W p) where
  tests : GeometricTests (globalCharacter Y.H) S
  basis : DistributionBasis (globalCharacter Y.H) S tests
  C : CoefficientFamilies.{0,0,0,0} basis
  mem : (⟨Y.H, globalTorus Y.H, globalCharacter Y.H, S, tests, basis, C⟩ : CoefficientCase F) ∈ W.cases
  labels : Finset ↥basis.Δunip
  matchLabel : ↥labels ↪ ↥Y.indices

namespace PlainOrbit

variable {Y} (J : PlainOrbit Y)

def coefficient (a : ↥J.labels) : ℂ :=
  J.C.bEll ⟨Y.l, Y.slice.descendant⟩ a.val.val

/-- Support outside the derived labels and comparison (2.12) on corresponding
labels together identify the two finite sums. -/
theorem sum_eq (hs : ∀ a ∉ Set.range J.matchLabel, Y.coefficient a = 0)
    (he : ∀ a, J.coefficient a = Y.coefficient (J.matchLabel a)) :
    ∑ a : ↥J.labels, J.coefficient a = ∑ a : ↥Y.indices, Y.coefficient a :=
  Fintype.sum_of_injective _ J.matchLabel.injective _ _ hs he

variable {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume}
    (V : LiftVolume m) {x : (G.component B.i).points} {hx : BoundedOutside S x}
    (R : StableIntegrand (B.period hK hu) B.quotient hx) (g : T.space)

/-- Expansion on one global orbit. The projected test values are computed
by integrals upstairs at individual unipotent labels. -/
structure Expansion where
  u : ↥J.labels → normOne q.globalKernel S → ℂ
  expand : ∀ z, R.weighted z = ∑ a : ↥J.labels, J.coefficient a * u a z
  integrable : ∀ a, Integrable (u a) V.dz
  projects : ∀ a, (∫ z, u a z ∂V.dz) = Y.slice.R.stable (J.matchLabel a).val g

variable {J V R g} (L : J.Expansion V R g)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hl : q.BoundedLift S B.i p.image x)

include L hsc hl in
/-- Before any appeal to induction, the coefficient on the right still
belongs to the system with trivial central datum. -/
theorem integrates_plain : m.Integrates (fun z => (∑' c, R.value c z) * CentralPeriod.weight (ζ := χ) z)
    ((Nat.card (StableComponents (Q.component (q.index B.i)).reductive p.image) : ℂ)⁻¹ *
      (∑ a : ↥J.labels, J.coefficient a) * A.endoscopic e g) := by
  have hs : (G.component B.i).Semisimple x :=
    (q.toCentralExtension.semisimple_map_iff B.i x).mp (hl.1.symm ▸ p.matchesAt.1)
  have hc := (semisimpleCentralizer F _ (G.component B.i).reductive x
    (((G.component B.i).semisimple_iff x).mp hs)).2 (hsc B.i)
  have hr := R.integrates_expansion V hc Finset.univ J.coefficient L.u L.expand
    (fun a _ => L.integrable a)
  have hn : Nat.card (StableComponents B.quotient.target (rationalPoints.map (q.map B.i) x)) =
      Nat.card (StableComponents (Q.component (q.index B.i)).reductive p.image) := by
    rw [hl.1]
  rw [← hn]
  simp only [L.projects, Y.stable_eq, ← Finset.sum_mul, ← mul_assoc] at hr
  exact hr

include L hsc hl in
/-- The integral equals the normalized inner sum times the ambient test
value once the unipotent coefficients have been compared. -/
theorem integrates (hs : ∀ a ∉ Set.range J.matchLabel, Y.coefficient a = 0)
    (he : ∀ a, J.coefficient a = Y.coefficient (J.matchLabel a)) :
    m.Integrates (fun z => (∑' c, R.value c z) * CentralPeriod.weight (ζ := χ) z)
      (Y.inner * A.endoscopic e g) := by
  rw [Y.inner_eq, ← J.sum_eq hs he]
  exact integrates_plain L hsc hl

end PlainOrbit
end Term
end StableBase
end Langlands.Stabilization.Geometric.Descent
