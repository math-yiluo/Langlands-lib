import Langlands.Endoscopy.Weighted.TransverseExpansion
import Langlands.Endoscopy.Weighted.TransverseLattice
import Langlands.Endoscopy.Weighted.PairedLocalPeeling

/-! # Stable comparison for individual auxiliary places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Classical

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {Γ : Type*} [Group Γ] {Place : Type*}

namespace RootInduction.Cuts
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
  (C : (trivial h).Cuts ι) (J : Set Place → Node S → ℂ) (W : Set Place) (L : ι)

theorem stable_base : C.stable J W ⊥ = J W (C.face ⊥).roots := by
  let R := (C.face ⊥).roots
  let T := rootTower σ S
  have : IsEmpty (T.proper R) := by
    refine ⟨fun q => (T.decrease R q).not_ge ?_⟩
    change R.val.ncard ≤ (T.child R q).val.ncard
    exact Set.ncard_le_ncard (C.base.subset.trans (T.child R q).property)
  exact T.stable_leaf _ R

theorem stable_vanish (hj : ∀ R, C.Admits L R → J W R = 0) : C.stable J W L = 0 := by
  apply (originalSystem D σ).stable_of_reconstruct (C.Admits L)
    (fun _ hr q => hr.step q) (J W) (fun _ => 0) _ _ (C.admits_roots L)
  intro R hr
  simp [CorootSystem.reconstruct, EndoscopicLifts.expand, hj R hr]

/-- Ordinary values for a transverse place in a fixed Levi. -/
def SingleRoot (i : D.I) (z : ℂ) : Prop :=
  ∀ R, C.Admits L R → J W R = if i ∈ R.val then z else 0

variable {V : Type*} [AddCommGroup V] (P : CenterPresentation ι D.Y V)
  (hc : ∀ A, P.center A = C.Z A)

include hc in
theorem stable_singleRoot {i : D.I} {z : ℂ} (hi : i ∈ C.roots L)
    (hf : P.rootIndex L (D.datum.coroot i) ≠ 0) (hj : C.SingleRoot J W L i z) :
    C.stable J W L = z / (P.rootIndex L (D.datum.coroot i) : ℂ) := by
  let B : Node S := ⟨insert i S, Set.subset_insert _ _⟩
  let A := originalSystem D σ
  have hB (R : Node S) : B.val ⊆ R.val ↔ i ∈ R.val :=
    Set.insert_subset_iff.trans (and_iff_left R.property)
  have hk : P.rootKernel (D.datum.coroot i) = A.center B.val := by
    ext χ
    rw [P.mem_rootKernel, hc, Z, C.base]
    constructor
    · rintro ⟨ha, he⟩
      refine ⟨ha.1, fun j hj => ?_⟩
      rcases Set.mem_insert_iff.mp hj with rfl | hjs
      · exact he
      · exact ha.2 j hjs
    · intro ha
      exact ⟨⟨ha.1, fun j hj => ha.2 j (Set.mem_insert_of_mem _ hj)⟩,
        ha.2 i (Set.mem_insert _ _)⟩
  have he : P.rootIndex L (D.datum.coroot i) = (C.Z L).relIndex (A.center B.val) := by
    rw [CenterPresentation.rootIndex, hc, hk]
  have hn (R : Node S) (hr : C.Admits L R) (hs : B.val ⊆ R.val) : A.incidenceIndex B R ≠ 0 := by
    have ht : A.center R.val ≤ A.center B.val := fun _ hx => ⟨hx.1, fun j hj => hx.2 j (hs hj)⟩
    rw [he, ← Subgroup.relIndex_mul_relIndex _ _ _ (C.le_center hr) ht] at hf
    exact (mul_ne_zero_iff.mp hf).2
  have hu (R : Node S) (hr : C.Admits L R) : J W R = if B.val ⊆ R.val then z else 0 := by
    rw [hj R hr, hB]
  have hs := A.stable_incidence B (C.Admits L) (fun _ hr q => hr.step q) (J W) z hu hn
    _ (C.admits_roots L)
  rw [CorootSystem.incidenceValue, ite_eq_left ((hB _).mpr hi)] at hs
  rw [he]
  exact hs

end RootInduction.Cuts

namespace PairedInterval
variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
  {M : LeviPair ρ} (I : PairedInterval M ι)
  (J : Set Place → Node M.first → ℂ) (K : Set Place → Node M.second → ℂ)
  (W : Set Place) (L : ι)

theorem scalar_base : pairedScalar M (I.pair ⊥) = 1 := by
  rw [← I.index, CenterPresentation.lattice_bot, CenterPresentation.lattice_bot,
    relativeIndex, AddSubgroup.relIndex_self]
  simp

/-- Ordinary input on an individual auxiliary place. The two directions
use a common norm, and the factor outside the length is the same. -/
def AuxiliaryAt (E : Type*) [NormedAddCommGroup E] : Prop :=
  (L = ⊥ ∧ J W (I.cuts₁.face ⊥).roots = K W (I.cuts₂.face ⊥).roots) ∨
  ((∀ R, I.cuts₁.Admits L R → J W R = 0) ∧ (∀ R, I.cuts₂.Admits L R → K W R = 0)) ∨
  ∃ (i : A.I) (j : B.I) (m n : ℕ) (a b : E) (z : ℂ),
    i ∈ I.cuts₁.roots L ∧ j ∈ I.cuts₂.roots L ∧
    I.first.RankOne I.second L (A.datum.coroot i) (B.datum.coroot j) m n ∧
    m • a = n • b ∧ I.cuts₁.SingleRoot J W L i (z * ‖a‖) ∧
      I.cuts₂.SingleRoot K W L j (z * ‖b‖)

theorem matches_auxiliary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ U, I.AuxiliaryAt J K W U E) : I.Matches J K W := by
  intro U
  rcases h U with ⟨rfl, hu⟩ | ⟨hj, hk⟩ | ⟨i, j, m, n, a, b, z, hi, hj, hr, he, ha, hb⟩
  · rw [I.scalar_base, Rat.cast_one, one_mul, I.cuts₁.stable_base, I.cuts₂.stable_base, hu]
  · rw [I.cuts₁.stable_vanish J W U hj, I.cuts₂.stable_vanish K W U hk, mul_zero]
  · have h₁ := (I.first.rootIndex_eq hr.left hr.finite_left).trans_ne hr.finite_left.relIndex_ne_zero
    have h₂ := (I.second.rootIndex_eq hr.right hr.finite_right).trans_ne hr.finite_right.relIndex_ne_zero
    have hl := hr.length_ratio (I.commensurable U) he
    rw [I.index] at hl
    have hl' := congrArg Complex.ofReal hl
    push_cast at hl'
    rw [I.cuts₁.stable_singleRoot J W U I.first I.first_center hi h₁ ha,
      I.cuts₂.stable_singleRoot K W U I.second I.second_center hj h₂ hb,
      mul_div_assoc, hl', mul_div_assoc, mul_left_comm]

end PairedInterval
end Langlands.Endoscopy.Weighted
