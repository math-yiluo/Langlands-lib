import Langlands.Stabilization.Geometric.LocalStableSourceGerms
import Langlands.Stabilization.Local.Weighted.DescentGeometryProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof

/-! # Elimination of induced arguments in the local comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain} {Q : StabilityDomain}
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {J : Type} [Fintype J]

/-- Split components and constant term charts for descent along `R ≤ M ≤ X`.
The triplets with split component strictly above the ambient one are earlier. -/
structure InducedDiagram (t : LocalTriplet X) (L : SourceLevi X M) (R : SourceSpace F)
    (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A] (J : Type) where
  inner : SourceLevi M R
  Y : J → SourceSpace F
  upper : ∀ j, SourceLevi X (Y j)
  lower : ∀ j, SourceLevi (Y j) R
  s : ∀ j, LocalTriplet (Y j)
  aG : Submodule ℝ A
  aM : Submodule ℝ A
  aR : Submodule ℝ A
  aL : J → Submodule ℝ A
  gm : aG ≤ aM
  strict : aM < aR
  gl : ∀ j, aG ≤ aL j
  lr : ∀ j, aL j ≤ aR
  prior : ∀ j, aG < aL j → TripletPrior (s j).kind (s j).dimSC t.kind t.dimSC

namespace InducedDiagram

variable (D : InducedDiagram t L R A J) (laws : DescentLaws.{0})

abbrev d (j : J) := descentD D.aG D.aR D.aM (D.aL j)

omit [Fintype J] in
theorem prior_of_d (j : J) (hj : D.d j ≠ 0) :
    TripletPrior (D.s j).kind (D.s j).dimSC t.kind t.dimSC := by
  apply D.prior j
  refine lt_of_le_of_ne (D.gl j) fun he => D.strict.ne ?_
  have h := ((descentD_ne_zero_iff D.gm D.strict.le (D.gl j) (D.lr j)).mp hj).2
  rwa [← he, sup_eq_left.mpr D.gm] at h

/-- Applying ordinary and endoscopic descent to the same induced argument. -/
theorem induced_defect (C : ComparisonInputs t L)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (c : ∀ j, ComparisonInputs (D.s j) (D.lower j)) (sel : ∀ j, D.d j ≠ 0 → P (c j))
    (τ : Dist R.tests) (hτ : τ ∈ sourceGeom R)
    (ord : C.invariant.integral ((D.inner.constant laws).dualMap τ) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap ((c j).invariant.integral τ))
    (endo : C.E.integral C.stable ((D.inner.constant laws).dualMap τ) =
      ∑ j, (D.d j : ℂ) • ((D.upper j).constant laws).dualMap ((c j).E.integral (c j).stable τ)) :
    weightedDefect C ((D.inner.constant laws).dualMap τ) = 0 := by
  rw [weightedDefect, LinearMap.sub_apply, ord, endo, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : D.d j = 0
  · rw [hz, Complex.ofReal_zero, zero_smul, zero_smul]
  have h := ih.1 (D.s j) (D.prior_of_d j hz) (D.lower j) (c j) (sel j hz)
  rw [(((sourceStabilityLaws R (D.Y j)).2.2 _ _).1 _).mp h τ hτ]

variable {W : Type} [Group W] (ZG ZM : Subgroup W) (ZL : J → Subgroup W)

abbrev e (j : J) := descentE D.aG D.aR D.aM (D.aL j) ZG ZM (ZL j)

omit [Fintype J] in
theorem prior_of_e (j : J) (hj : D.e ZG ZM ZL j ≠ 0) :
    TripletPrior (D.s j).kind (D.s j).dimSC t.kind t.dimSC := by
  apply D.prior_of_d j
  intro hz
  apply hj
  unfold d at hz
  simp [e, descentE, hz]

/-- Stable descent on the principal datum, using only stability at earlier
triplets and stability of the common regular rows of the constant terms. -/
theorem induced_principal (S : StableInputs t L) (B : LocalSystemB X)
    (ih : LocalInductionHypotheses (StabilityAssertion Q) t L)
    (s : ∀ j, StableInputs (D.s j) (D.lower j)) (b : ∀ j, LocalSystemB (D.Y j))
    (sel : ∀ j, D.e ZG ZM ZL j ≠ 0 → Q (s j))
    (rows : ∀ j, D.e ZG ZM ZL j ≠ 0 → ∀ p ∈ (D.upper j).L.regular,
      ((D.upper j).constant laws).dualMap
        (stableRow (D.Y j).tests (sourceRows (D.Y j) (s j).ambient) p) ∈
          stableDual X.tests (sourceRows X S.ambient))
    (τ : Dist R.tests) (hτ : ∀ j, D.e ZG ZM ZL j ≠ 0 → τ ∈ stableSourceGeom R (s j).levi)
    (desc : S.integral B ((D.inner.constant laws).dualMap τ) =
      ∑ j, (D.e ZG ZM ZL j : ℂ) • ((D.upper j).constant laws).dualMap ((s j).integral (b j) τ))
    (f : X.tests.Q) (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient)) :
    S.integral B ((D.inner.constant laws).dualMap τ) f = 0 := by
  rw [desc, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hz : D.e ZG ZM ZL j = 0
  · rw [hz, Complex.ofReal_zero, zero_smul, LinearMap.zero_apply]
  have h := ih.1 (D.s j) (D.prior_of_e ZG ZM ZL j hz) (D.lower j) (s j) (sel j hz) (b j)
  have hst := (((sourceStabilityLaws R (D.Y j)).2.2 _ _).2 _).mp h τ (hτ j hz)
  have hu := Equisingular.stable_detect (D.upper j) (s j).ambient ((D.upper j).constant laws f)
    (fun p hp => apply_eq_zero_of_mem_stableDual (rows j hz p hp) hf)
  rw [LinearMap.smul_apply, LinearMap.dualMap_apply, apply_eq_zero_of_mem_stableDual hst hu,
    smul_zero]

end InducedDiagram
end Langlands.Stabilization.Geometric
