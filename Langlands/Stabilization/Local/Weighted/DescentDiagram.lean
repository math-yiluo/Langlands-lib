import Langlands.Stabilization.Local.Weighted.DescentIndex
import Langlands.Stabilization.Local.Weighted.LeviRegrouping
import Langlands.Stabilization.Local.Weighted.WeightedTransfer

/-! # Descent diagrams for effective endoscopic parameters -/

noncomputable section
open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

/-- The identifications of split spaces, fixed centers and parameter sets used
in MW II.1.14(3)–(5). Only the fibers over elliptic data with `d ≠ 0` matter.
Translation by a lift identifies such a fiber with the projection kernel. -/
structure DescentDiagram (Λ T : Type*) (U : Λ → Type*) (A : Type*) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (H : Type*) [CommGroup H]
    extends LeviProjection Λ T U where
  G : Submodule ℝ A
  M : Submodule ℝ A
  R : Submodule ℝ A
  L : Λ → Submodule ℝ A
  P : T → Submodule ℝ A
  hGM : G ≤ M
  hMR : M ≤ R
  hGL : ∀ l, G ≤ L l
  hLR : ∀ l, L l ≤ R
  hGP : ∀ t, G ≤ P t
  hPM : ∀ t, P t ≤ M
  hPL : ∀ l t, leviElliptic l (project l t) → P t ≤ L l
  elliptic : ∀ t, ambientElliptic t ↔ P t = G
  m : ℕ
  r : ℕ
  hm : m ≠ 0
  hl : ∀ l u, leviElliptic l u → leviIndex l u ≠ 0
  G' : T → Subgroup H
  M' : Subgroup H
  L' : ∀ l, U l → Subgroup H
  lifts : ∀ l, descentD G R M (L l) ≠ 0 →
    ∀ u, leviElliptic l u → ∃ t, project l t = u
  centers : ∀ l, descentD G R M (L l) ≠ 0 → ∀ t, leviElliptic l (project l t) →
    ∃ C : DescentCenters H, C.G' = G' t ∧ C.M' = M' ∧ C.L' = L' l (project l t) ∧
      centerIndex C.G C.G' = ambientIndex t ∧ centerIndex C.M C.M' = m ∧
      centerIndex C.L C.L' = leviIndex l (project l t) ∧ centerIndex C.R C.R' = r ∧
      Nonempty ({s // project l s = project l t} ≃ C.projection.ker)

namespace DescentDiagram

variable {Λ T : Type*} {U : Λ → Type*} {A : Type*} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] {H : Type*} [CommGroup H]
  (D : DescentDiagram Λ T U A H)

/-- Endoscopic descent coefficient for a pair in (3). Only values at
elliptic pairs are used, so the original split coordinates suffice. -/
def e (t : T) (l : Λ) : ℂ :=
  descentE D.G D.R D.M (D.L l) (D.G' t) D.M' (D.L' l (D.project l t))

/-- The right side of stable descent after transferring the tests and
identifying the projected Levi terms. -/
def terms [Fintype Λ] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (X : ∀ l, U l → V) (t : T) : V :=
  ∑ l, if D.leviElliptic l (D.project l t) then D.e t l • X l (D.project l t) else 0

/-- Compare the diagram with the actual weights of the transferred sums. -/
def Matches {W : Type*} [Group W] [TopologicalSpace W] {B : Tests} {C : Λ → Tests}
    (E : T → WeightedTransfer B W) (F : ∀ l, U l → WeightedTransfer (C l) W) : Prop :=
  (∀ t, (E t).datum.IsElliptic ↔ D.ambientElliptic t) ∧
  (∀ t, matrixCenterIndex (E t).datum = D.ambientIndex t) ∧
  (∀ l u, (F l u).datum.IsElliptic ↔ D.leviElliptic l u) ∧
  (∀ l u, matrixCenterIndex (F l u).datum = D.leviIndex l u)

end DescentDiagram
end Langlands.Stabilization.Local.Weighted
