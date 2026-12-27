import Langlands.Stabilization.Ordinary.Local.IndividualGermExpansion

/-! # The upper integral in the regrouping of proper germ terms -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {H T : Type} {V : H → Type}

/-- A stable geometric argument for a Levi datum and a bijection of its
ambient parameters with the lifts of `v`. The individual terms and centre
indices match before taking either weighted sum. -/
def LiftedGermFibre (π : LeviProjection H T V) (Y : T → H → Dist X.tests)
    (l : H) (v : V l) (C : ComparisonInputs t L) (x : Dist M.tests) : Prop :=
  ∃ (i : C.E.Idx) (δ : stableGeom (C.E.levi i).Y)
    (e : (C.E.ambient i).E.K ≃ {j // π.project l j = v}),
    π.leviIndex l v = matrixCenterIndex (C.E.levi i).datum ∧
    x = (C.E.levi i).transfer.dualMap δ.val ∧
    ∀ k, π.ambientElliptic (e k).val ∧
      π.ambientIndex (e k).val = matrixCenterIndex ((C.E.ambient i).E.entry k).datum ∧
      Y (e k).val l = ((C.E.ambient i).E.entry k).transfer.dualMap (C.stable i k δ)

/-- The lower sum of transferred arguments, with their parameter lifts
specified only on the elliptic part of the Levi parameter space. -/
def LiftedGermRow [∀ l, Fintype (V l)] (π : LeviProjection H T V) (n : ℕ)
    (Y : T → H → Dist X.tests) (l : H) (C : ComparisonInputs t L) (z : Dist M.tests) : Prop :=
  ∃ u : V l → Dist M.tests,
    (∀ v, π.leviElliptic l v → LiftedGermFibre π Y l v C (u v)) ∧ π.lower n l u = z

end

/-- Recognition of the inner sum in MW II.2.6 (4), for arbitrary Levi
indices including the distinguished diagonal index of `FibreGermValue`. -/
def GermFibreEvaluationStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X M : SourceSpace F)
    (t : LocalTriplet X) (L : SourceLevi X M) (C : ComparisonInputs t L)
    (H T : Type) [Fintype T] (V : H → Type) [∀ l, Fintype (V l)]
    (π : LeviProjection H T V) (n : ℕ) (Y : T → H → Dist X.tests) (l : H) (z : Dist M.tests),
    (∀ v, LiftedGermFibre π Y l v C z →
      π.leviIndex l v ≠ 0 ∧ z ∈ sourceGeom M ∧ π.fiber Y l v = C.E.integral C.stable z) ∧
    (LiftedGermRow π n Y l C z →
      (∀ v, π.leviElliptic l v → π.leviIndex l v ≠ 0) ∧ z ∈ sourceGeom M ∧
      ∃ u : V l → Dist M.tests,
        (∀ v, π.leviElliptic l v → u v ∈ sourceGeom M ∧
          π.fiber Y l v = C.E.integral C.stable (u v)) ∧ π.lower n l u = z)

end Langlands.Stabilization.Ordinary.Local
