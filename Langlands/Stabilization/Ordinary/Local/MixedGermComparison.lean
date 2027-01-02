import Langlands.Stabilization.Ordinary.Local.MixedGermCentres

/-! # Comparing mixed forms on the original regular rows -/

noncomputable section
open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.WeightedReal
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- A test paired with zero, or a weighted defect paired with the difference
of its top terms on regular indices, evaluated on the same ambient test. -/
def GermSliceGenerator {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : GermCentre M)
    (p : (↥(sourceGeom M) → ℂ) × (Regular M.α → ℂ)) : Prop :=
  (∃ q : M.tests.Q, p = (fun δ => δ.val q, 0)) ∨
    ∃ (t : LocalTriplet X) (C : ComparisonInputs t L) (U : GermCentre X)
      (P : ComparisonDomain) (Q : GermPairDomain) (J : Type) (_ : Fintype J)
      (m : J → GermPairTerm P Q t L D) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests)
      (f : X.tests.Q),
      LocalInductionHypotheses (ComparisonAssertion P) t L ∧
      LocalInductionHypotheses (GermPairAssertion Q) t L ∧
      PairedGermExpansion C U m gE g ∧
      p = (fun δ => weightedDefect C δ.val f, fun i => (gE - g) (M.tests.eval i) f)

/-- Only the total top contribution has to vanish as a germ on ambient regular rows. -/
def MixedWeightedGermSlice {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : GermCentre M) (b : ↥(sourceGeom M) → ℂ) : Prop :=
  ∃ r, (b, r) ∈ Submodule.span ℂ {p | GermSliceGenerator L D p} ∧
    ∀ᶠ i in regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular, r i = 0

/-- In the presence of local test representatives at the real places and
weighted decompositions of finite-place slices, the regular comparison as
a product germ suffices for the comparison on all the given spaces. -/
def MixedGermComparisonStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : W → Type) [∀ w, Field (F w)] [∀ w, ValuativeRel (F w)]
    [∀ w, TopologicalSpace (F w)] [∀ w, IsNonarchimedeanLocalField (F w)] [∀ w, CharZero (F w)]
    (X M : ∀ w, SourceSpace (F w)) (L : ∀ w, SourceLevi (X w) (M w))
    (Z : ∀ w, Set (GermCentre (M w))),
    (∀ w, Nonempty (LocalTriplet (X w))) → (∀ w, GermCentreCover (Z w)) →
    ∀ (V : Type) [Finite V] [DecidableEq V] (K : V → MW.KSpace)
      (T : ∀ v, MW.KLeviSpace (K v)) (B : ∀ v i, (T v).Cover i)
      (R : ∀ v, (T v).InducedSpace (B v)) (C : ∀ v, KOrbital.Data (R v).toKSpace),
      (∀ v, ∀ i : (T v).support, FiniteGeometricOuterOrder ((K v).θ i.val)) →
      (∀ v, kEquiCharts (R v) (C v)) →
      let D := fun w => ↥(sourceGeom (M w))
      let E := fun v => ↥(kEquiGeom (R v) (C v)) ⊗[ℂ] DualMes (C v)
      let N := fun w (a : Z w) => regularNear (M w).tests a.val.index {a.val.c}
      ∀ H G : MultilinearMap ℂ D (MultilinearMap ℂ E ℂ),
        (∀ (a : ∀ w, ↥(Z w)) (δ : ∀ w, D w), (∀ w, (δ w).val ∈ (a w).val.distributions) →
          ∀ x v, kEquiLocal (R v) (C v) ((H δ).toLinearMap x v) ∧
            kEquiLocal (R v) (C v) ((G δ).toLinearMap x v)) →
        (∀ y, (∀ v, kMeasuredRegular (R v) (C v) (y v)) → ∀ a : ∀ w, ↥(Z w),
          ∀ (δ : ∀ w, D w) (w : W),
            (∀ u, u ≠ w → (δ u).val ∈ (a u).val.distributions ∨
              ∃ i ∈ (L u).L.regular, (δ u).val = (M u).tests.eval i) →
            MixedWeightedGermSlice (L w) (a w).val (fun τ =>
              H (Function.update δ w τ) y - G (Function.update δ w τ) y)) →
        (H = G ↔ ∀ y, (∀ v, kMeasuredRegular (R v) (C v) (y v)) →
          ∀ a : ∀ w, ↥(Z w), ∀ᶠ i in Filter.pi (fun w => N w (a w)),
            (∀ w, i w ∈ (L w).L.regular) → ∀ δ : ∀ w, D w,
              (∀ w, (δ w).val = (M w).tests.eval (i w)) → H δ y = G δ y)

end Langlands.Stabilization.Ordinary.Local
