import Langlands.Representation.CuspidalInduction.OrdinaryGeneration
import Langlands.Representation.CuspidalInduction.Levels
import Langlands.Geometry.Building.KPLocalTorusCharacterFiltration

/-! A strict cut is the directed union of all deeper weak cuts.
This step uses no discreteness of the torus filtration. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj NNReal
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G)

theorem roots_mono (x : B.Apartment) {p q : ℝ → Prop} (e : ∀ t, p t → q t) :
    rootsAt B x p ≤ rootsAt B x q :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun m => iSup_le fun d =>
    iSup_le fun h => generator B m d (e _ h)

theorem threshold (x : B.Apartment) (r : ℝ≥0) (T : ℝ≥0 → Subgroup (rationalPoints G)) :
    (⨆ s > r, T s ⊔ rootsAt B x ((s : ℝ) ≤ ·)) =
      (⨆ s > r, T s) ⊔ rootsAt B x ((r : ℝ) < ·) := by
  apply le_antisymm
  · refine iSup₂_le fun s hs => sup_le_sup (le_iSup₂_of_le s hs le_rfl) ?_
    apply roots_mono
    exact fun _ h => lt_of_lt_of_le (NNReal.coe_lt_coe.mpr hs) h
  refine sup_le (iSup₂_le fun s hs => le_iSup₂_of_le s hs le_sup_left) ?_
  unfold rootsAt
  refine iSup_le fun a => iSup_le fun ψ => iSup_le fun m => iSup_le fun d =>
    iSup_le fun t => ?_
  let s : ℝ≥0 := ⟨ψ x, r.coe_nonneg.trans (le_of_lt t)⟩
  have hs : r < s := t
  refine le_iSup₂_of_le s hs (le_sup_of_le_right ?_)
  exact generator B (accept := ((s : ℝ) ≤ ·)) (x := x) m d le_rfl

def above {A : Type*} [Group A] (U : ℝ≥0 → Subgroup A) (r : ℝ≥0) :=
  ⨆ s > r, U s

theorem mem_above {A : Type*} [Group A] {U : ℝ≥0 → Subgroup A} (h : Antitone U)
    (r : ℝ≥0) (g : A) : g ∈ above U r ↔ ∃ s > r, g ∈ U s :=
  Levels.mem U h r g

def closedBound (T : ℝ≥0 → Subgroup (rationalPoints G)) (x : B.Apartment) (r : ℝ≥0) :=
  T r ⊔ rootsAt B x ((r : ℝ) ≤ ·)

def openBound (T : ℝ≥0 → Subgroup (rationalPoints G)) (x : B.Apartment) (r : ℝ≥0) :=
  above T r ⊔ rootsAt B x ((r : ℝ) < ·)

theorem threshold_of_eq (x : B.Apartment) (r : ℝ≥0)
    (T U : ℝ≥0 → Subgroup (rationalPoints G))
    (h : ∀ t, U t = closedBound B T x t) :
    above U r = openBound B T x r := by
  rw [funext h]
  exact threshold B x r T

end CuspidalInduction.OrdinaryDepth
