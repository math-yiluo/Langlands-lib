import Langlands.Stabilization.Ordinary.Local.NoncentralStableGermDescent
import Langlands.Stabilization.Ordinary.Local.StableSliceGeneration
import Langlands.Stabilization.Ordinary.Local.StableGermExpansion

/-! # Stable expansion and comparison using a generating centralizer slice -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- The expansion for the stable source, support of its top germ on the
full filter and the value after centralizer descent for every representative. -/
def NoncentralStableGermSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M Y R : SourceSpace F}
    {L : SourceLevi X M} {N : SourceLevi Y R} {t : LocalTriplet X} {v : LocalTriplet Y}
    {S : StableInputs t L} {C : StableInputs v N} {D : GermCentre M} {U : GermCentre X}
    {A : GermCentre R} {B : GermCentre Y} (W : StableGermSlice S C D U A B) (Z : LocalSystemB X),
    W.P.CoversNear L N → RationalGermCuts N A →
    (∀ b ∈ equisingularValues N A, Nonempty (OrbitRepresentatives R.α (A.param.fibre b))) →
    let I := S.invariant Z
    ∀ (K : ∀ j : I.Λ, InvariantInputs (I.levis j).upper)
      (u : ∀ j : I.Λ, Dist M.tests →ₗ[ℂ] sourceGeom (I.levis j).Y)
      (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
      (T h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests)
      (q : Dist R.tests →ₗ[ℂ] Dist Y.tests)
      (E : EllipticGermDescent I D U W.near W.r.dualMap (StableGermSlice.weight S) (W.rows h q)),
    (E.same ↔ W.same) → E.Reduction → (∀ y j, (E.W y).Proper j (K j) (u j)) →
    RawOrbitalExpansion I D K u U g → LowerGermRecursion I D K u →
    (W.same → StableGermValues C A B q) →
    ∀ (P : SystemDomain) (Q : StabilityDomain) (G : StableGermDomain)
      (H : Type) [Fintype H] (m : H → StableGermTerm Q G S D)
      (J : ∀ l, ComparisonInputsB t (m l).levi.upper)
      (k : ∀ l, Dist M.tests →ₗ[ℂ] Dist (m l).levi.Y.tests),
    LocalInductionHypotheses P.assertion t L →
    (∀ l, P (J l) ∧ (J l).inner = (m l).rows) →
    let M₀ := ∑ l, ((m l).rows.invariant Z).integral.comp (k l)
    invariantProperTerms I K u =ᶠ[D.near (equisingularSupport L)]
      (I.integral.comp D.ordinary + M₀ : Dist M.tests →ₗ[ℂ] Dist X.tests) →
    let V := stableEquisingularSupport L S.levi
    TargetGermCharts U S.E.entry (D.near V) (fun j => (S.lower Z j).exists_extend.choose) T h →
    StableProperGermFibres Z m J k T →
    let M₁ := ∑ l, ((m l).rows.integral Z).comp (m l).g
    let s := stableWeighted (fun j => (S.E.entry j).entry) g h
    map W.r.dualMap W.near = D.near V ∧
    D.Expansion U V (S.integral Z) M₁ s ∧ StableGermValues S D U s ∧
    ∀ s', D.Expansion U V (S.integral Z) M₁ s' →
      s' =ᶠ[D.near V] s ∧ StableGermValues S D U s' ∧
      ∀ᶠ x in W.near, s' (W.r.dualMap x) = if W.same then
        (Nat.card W.projection.ker : ℂ)⁻¹ • W.c.dualMap (q x) else 0

end Langlands.Stabilization.Ordinary.Local
