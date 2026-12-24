import Langlands.Endoscopy.CoTempered.ComponentReference

/-! # One admissible piece for all occurrences of a cell -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric Saturation
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe g i r l u v

/-- Geometry kept fixed as the target parabolic varies. The point map
represents the projected source point modulo the source radical, and the
character is the combined scalar on the refined parabolic. -/
structure CellData (H : Type g) [Group H] (L : Type l) [Group L] where
  w : H
  R : Subgroup H
  U : Subgroup L
  point : R →* L
  scalar : R →* ℂˣ

namespace CellData
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} {L : Type l} [Group L] (X : CellData H L)
    (C : IndexTwo.TerminalData D ι) {Q : Subgroup H} (p : Q →* L) (χ : L →* ℂˣ)
    (s : Finset ι)

open StableCell

/-- One stable cell realizing the given geometry. -/
structure AtFace where
  cell : StableCell C s Q X.w
  compact : CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) X.w))
  le : X.R ≤ C.P s
  mem : ∀ x : C.P s, x.val ∈ X.R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) X.w
  range : (cell.radicalMap p).range = X.U
  trivial : X.U ≤ χ.ker
  congr : ∀ x, X.point x * (p (sourcePoint le mem x))⁻¹ ∈ X.U
  factor : ∀ x, X.scalar x = cell.ratio le mem x * χ (p (sourcePoint le mem x))

variable {X C p χ s} {t : Finset ι} (a : X.AtFace C p χ s) (b : X.AtFace C p χ t)

theorem AtFace.agrees : a.cell.Agrees b.cell p X.U a.le a.mem b.le b.mem := by
  have hp (x : X.R) : p (sourcePoint a.le a.mem x) * (p (sourcePoint b.le b.mem x))⁻¹ ∈ X.U := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
      X.U.mul_mem (X.U.inv_mem (a.congr x)) (b.congr x)
  refine ⟨a.range, b.range, ?_, hp⟩
  intro x
  have hχ : χ (p (sourcePoint a.le a.mem x) * (p (sourcePoint b.le b.mem x))⁻¹) = 1 :=
    a.trivial (hp x)
  rw [map_mul, map_inv, mul_inv_eq_one] at hχ
  have h := (a.factor x).symm.trans (b.factor x)
  rw [hχ] at h
  exact mul_right_cancel h

variable (σ : Induction.SmoothRep.{0,g,r} ℂ Q) (B : Module.End ℂ σ.obj)
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    {n : ℕ} (d : OrderedDoubleCosets Q (C.P s) n) (j : Fin n)

private theorem match_of_eq {w : H} (c : StableCell C s Q w)
    (hc : CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) w)))
    {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)
    (hw : d.representative j = w) (hU : IsLimitOfCompactSubgroups (C.U s))
    (F : Piece.{g,u} H) (m : Presented D R (c.refined σ hR hJ) (c.operator σ B hB) F) :
    OrbitMatch C s c.hs σ B d j F := by
  subst w
  exact orbitMatch σ B hR d j c hB hJ hU F m

theorem AtFace.orbitMatch (hw : d.representative j = X.w)
    (hU : IsLimitOfCompactSubgroups (C.U s)) (F : Piece.{g,u} H)
    (m : Presented D X.R (a.cell.refined σ a.le a.mem) (a.cell.operator σ B hB) F) :
    OrbitMatch C s a.cell.hs σ B d j F :=
  match_of_eq σ B hQ hB d j a.cell a.compact a.le a.mem hw hU F m

variable [CompactSpace (LeftQuotient Q)] [SigmaCompactSpace H]
    (A : Langlands.SmoothRep.{0,g,max g v} ℂ G)
    (q : (Langlands.SmoothRep.restrictSubgroup H A).representation.Equiv (smoothInduced Q σ.obj.ρ))
    (hq : ∀ f x, eval Q σ.obj.ρ (q (A.representation D.ε f)) x =
      B (eval Q σ.obj.ρ (q f) (C.action.θ x)))

include hq in
private theorem reference_of_eq {w : H} (c : StableCell C s Q w)
    (hc : CompactSpace (LeftQuotient (orbitStabilizer Q (C.M s) w)))
    {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)
    (hw : d.representative j = w) (hj : IsFixed d C.action.θ j)
    (hU : IsLimitOfCompactSubgroups (C.U s)) (adm : IsAdmissible (smoothInduced (C.P s) (coeff C A s).ρ)) :
    ∃ F : Piece.{g,max g r} H, Presented D R (c.refined σ hR hJ) (c.operator σ B hB) F := by
  subst w
  exact reference σ B hR A q hq d j c hB hJ hj hU adm

variable (X C p χ)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ L V)
    (e : σ.obj.ρ.Equiv ((twist χ ρ).comp p))
    (hU : ∀ s, IsLimitOfCompactSubgroups (C.U s))
    (adm : ∀ s, IsAdmissible (smoothInduced (C.P s) (coeff C A s).ρ))

/-- A piece models every fixed occurrence of the given datum. -/
def Models (F : Piece.{g,max g r} H) : Prop :=
  ∀ {s : Finset ι} (a : X.AtFace C p χ s) {n : ℕ} (d : OrderedDoubleCosets Q (C.P s) n)
    (j : Fin n), d.representative j = X.w → IsFixed d C.action.θ j →
    OrbitMatch C s a.cell.hs σ B d j F

include hB hq e hU adm in
/-- Select a single piece by taking any reference occurrence, with an
arbitrary default if the datum is never used. -/
theorem exists_models (F₀ : Piece.{g,max g r} H) :
    ∃ F, X.Models C p χ σ B F := by
  by_cases h : ∃ (s : Finset ι) (_ : X.AtFace C p χ s) (n : ℕ) (d : OrderedDoubleCosets Q (C.P s) n)
      (j : Fin n), d.representative j = X.w ∧ IsFixed d C.action.θ j
  · obtain ⟨s, a, n, d, j, hw, hj⟩ := h
    obtain ⟨F, m⟩ := reference_of_eq σ B hQ hB d j A q hq a.cell a.compact a.le a.mem hw hj
      (hU s) (adm s)
    refine ⟨F, fun {t} b {_} d' j' hw' _ => b.orbitMatch σ B hQ hB d' j' hw' (hU t) F ?_⟩
    exact (b.agrees a).presented σ χ ρ e b.trivial B hB m
  · exact ⟨F₀, fun {s} a {n} d j hw hj => (h ⟨s, a, n, d, j, hw, hj⟩).elim⟩

end CellData
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
