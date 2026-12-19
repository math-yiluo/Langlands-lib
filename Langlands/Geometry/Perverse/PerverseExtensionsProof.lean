import Langlands.Geometry.Perverse.PerverseExtensions
import Langlands.Geometry.Perverse.MiddleAmplitudeProof

/-! # Reconstructing an extension-stable property from the graded factors -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] (t : TStructure C)

/-- Shifting the upper truncation triangle identifies its first term. -/
def shiftTruncLEIso (K : C) (a n b : ℤ) (h : n + b = a) :
    ((t.truncLE a).obj K)⟦n⟧ ≅ (t.truncLE b).obj (K⟦n⟧) := by
  let T := (t.triangleLEGE a (a + 1) rfl).obj K
  have ht := Triangle.shift_distinguished T (t.triangleLEGE_distinguished _ _ rfl K) n
  have h₁ := t.isLE_shift ((t.truncLE a).obj K) a n b h
  have h₃ := t.isGE_shift ((t.truncGE (a + 1)).obj K) (a + 1) n (b + 1) (by omega)
  have := t.isIso₁_truncLE_map_of_isGE (T⟦n⟧) ht b (b + 1) rfl h₃
  let e := asIso ((t.truncLE b).map (T⟦n⟧).mor₁)
  exact (asIso ((t.truncLEι b).app (((t.truncLE a).obj K)⟦n⟧))).symm ≪≫ e

/-- Shifting the lower truncation triangle identifies its last term. -/
def shiftTruncGEIso (K : C) (a n b : ℤ) (h : n + b = a) :
    ((t.truncGE a).obj K)⟦n⟧ ≅ (t.truncGE b).obj (K⟦n⟧) := by
  let T := (t.triangleLEGE (a - 1) a (by omega)).obj K
  have ht := Triangle.shift_distinguished T
    (t.triangleLEGE_distinguished (a - 1) a (by omega) K) n
  have h₁ := t.isLE_shift ((t.truncLE (a - 1)).obj K) (a - 1) n (b - 1) (by omega)
  have h₃ := t.isGE_shift ((t.truncGE a).obj K) a n b h
  have := t.isIso₂_truncGE_map_of_isLE (T⟦n⟧) ht (b - 1) b (by omega) h₁
  exact asIso ((t.truncGEπ b).app (((t.truncGE a).obj K)⟦n⟧)) ≪≫
    (asIso ((t.truncGE b).map (T⟦n⟧).mor₂)).symm

def gradedPieceIso (K : C) (i : ℤ) :
    (t.truncGELE i i).obj K ≅ ((t.truncGELE 0 0).obj (K⟦i⟧))⟦-i⟧ :=
  (shiftShiftNeg _ i).symm ≪≫ (shiftFunctor C (-i)).mapIso
    (shiftTruncGEIso t ((t.truncLE i).obj K) i i 0 (by omega) ≪≫
      (t.truncGE 0).mapIso (shiftTruncLEIso t K i i 0 (by omega)))

variable (K : C) (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  [P.IsTriangulatedClosed₂] (hg : ∀ i : ℤ, P ((t.truncGELE i i).obj K))

include hg

private lemma upperTruncation (a : ℤ) [t.IsGE K a] (n : ℤ) : P ((t.truncLE n).obj K) := by
  by_cases h : n < a
  · exact P.prop_of_isZero ((t.isGE_iff_isZero_truncLE_obj n (n + 1) rfl K).mp
      (t.isGE_of_ge K (n + 1) a (by omega)))
  have ih := upperTruncation a (n - 1)
  have := t.isIso_truncLE_map_truncLEι_app (n - 1) n (by omega) K
  exact P.ext_of_isTriangulatedClosed₂ _ (t.triangleLEGE_distinguished
    (n - 1) n (by omega) ((t.truncLE n).obj K))
    (P.prop_of_iso (asIso ((t.truncLE (n - 1)).map ((t.truncLEι n).app K))).symm ih)
    (hg n)
termination_by (n + 1 - a).toNat
decreasing_by omega

private lemma lowerTruncation (b : ℤ) [t.IsLE K b] (n : ℤ) : P ((t.truncGE n).obj K) := by
  by_cases h : b < n
  · exact P.prop_of_isZero ((t.isLE_iff_isZero_truncGE_obj (n - 1) n (by omega) K).mp
      (t.isLE_of_le K b (n - 1) (by omega)))
  have ih := lowerTruncation b (n + 1)
  have := t.isIso_truncGE_map_truncGEπ_app (n + 1) n (by omega) K
  let e := asIso ((t.truncGE (n + 1)).map ((t.truncGEπ n).app K))
  exact P.ext_of_isTriangulatedClosed₂ _ (t.triangleLEGE_distinguished
    n (n + 1) rfl ((t.truncGE n).obj K))
    (P.prop_of_iso ((t.truncGELEIsoLEGE n n).app K) (hg n))
    (P.prop_of_iso e ih)
termination_by (b + 1 - n).toNat
decreasing_by omega

lemma of_graded_factors (hb : t.bounded K) :
    P K ∧ ∀ n : ℤ, P ((t.truncLE n).obj K) ∧ P ((t.truncGE n).obj K) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hb
  have h := upperTruncation t K P hg a
  exact ⟨P.prop_of_iso (asIso ((t.truncLEι b).app K)) (h b),
    fun n ↦ ⟨h n, lowerTruncation t K P hg b n⟩⟩

end

attribute [local instance 30000] adicDerived

theorem perverseExtensions : PerverseExtensionsStatement.{u} := by
  intro F _ hF ℓ _ hne X _ p _ _
  let h := hasMiddleCut F hF ℓ hne X p 0
  let t := middleTStructure ℓ X h
  obtain ⟨_, _, hb, _⟩ := middleAmplitude F hF ℓ hne X p
  intro _ _ K
  refine ⟨fun i ↦ ⟨gradedPieceIso t K i⟩, fun P hp hg ↦ ?_⟩
  obtain ⟨_, _, _⟩ := hp
  exact of_graded_factors t K P (fun i ↦ P.prop_of_iso (gradedPieceIso t K i).symm (hg i)) (hb K)

end Langlands.Geometry.Perverse
