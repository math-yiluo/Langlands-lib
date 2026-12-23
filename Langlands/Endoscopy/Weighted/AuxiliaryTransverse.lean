import Langlands.Endoscopy.Weighted.TransverseRoot

/-! # Standard auxiliary comparison for a transverse root -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Classical GMFamily
open scoped ValuativeRel
universe u x y a b c v w
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum.{a,b,c}} {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

/-- The bottom mass and the common contribution on relative lines containing the root. -/
def LeviSpaces.transverseValue {ι : Type*} [PartialOrder ι] [OrderBot ι] (G : LeviSpaces ι V)
    (N : ι) (retains : Prop) (m z : ℂ) : ℂ :=
  if N = ⊥ then m else if Module.finrank ℝ (G.relative N) = 1 ∧ retains then z else 0

/-- The table in the inducing coordinates, before passing to any particular
presentation of the induced subsystem. -/
def transverseTable (e : V ≃ₗ[ℝ] RealCocharacters D) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (i : D.I) (m z : ℂ) (R : Node S) : ℂ :=
  if R.val = S then m else
    if Module.finrank ℝ (relativeFlat e ρ S R.val) = 1 ∧ i ∈ R.val then z else 0

theorem InvariantCut.finrank_fixedSpaces (h : InvariantCut σ M)
    (e : V ≃ₗ[ℝ] RealCocharacters D) (N : h.Interval) :
    Module.finrank ℝ ((h.fixedSpaces e).relative N) =
      Module.finrank ℝ ((h.spaces e).relative N) := by
  have hm := InvariantCut.relativeFlat_eq_map e σ (⊥ : h.Interval).roots N.roots
  rw [relativeSpace, InvariantCut.centralSpace_relativeRoots] at hm
  change Module.finrank ℝ _ = Module.finrank ℝ (relativeFlat e σ (⊥ : h.Interval).roots N.roots)
  rw [hm, Submodule.finrank_map_subtype_eq]
  rfl

theorem InducedDatum.transverse_nodeAt {R : Node S} (F : InducedDatum ρ R)
    {k : InvariantCut F.η F.T} (e : V ≃ₗ[ℝ] RealCocharacters D) (B : k.Interval)
    (i : D.I) (m z : ℂ) :
    (k.fixedSpaces (F.frame e)).transverseValue B (i ∈ (F.nodeAt B).val) m z =
      transverseTable e ρ S i m z (F.nodeAt B) := by
  have hu : (k.spaces (F.frame e)).relative B = relativeFlat e ρ S (F.nodeAt B).val := by
    rw [LeviSpaces.relative, InvariantCut.flat, InvariantCut.flat, InvariantCut.Interval.roots_bot,
      F.flat_push, F.flat_push, F.push_base]
    rfl
  simp only [LeviSpaces.transverseValue, transverseTable, F.nodeAt_eq_base, k.finrank_fixedSpaces]
  rw [hu]

namespace InvariantCut
variable (h : InvariantCut σ M) (he : InvariantFrame σ e)
  (H : (h.cuts E).Centers (h.spaces e)) {i : D.I}

private theorem subset_of_admits {N : h.Interval} {R : Node S} (hr : (h.cuts E).Admits N R) :
    R.val ⊆ N.roots := by
  induction hr with
  | initial ht =>
    obtain ⟨_, _, hz⟩ := ht
    rw [hz]
    exact fun _ hi => hi.1
  | step _ _ ih => exact fun _ hi => ih hi.1

include he in
theorem evaluate_transverse (N : h.Interval) (hi : i ∉ M) (m z : ℂ) :
    H.coset.evaluate (transverseTable e ρ S i m z) N =
      (h.fixedSpaces e).transverseValue N (i ∈ N.roots) m z := by
  rw [LeviSpaces.transverseValue, h.finrank_fixedSpaces]
  by_cases hn : N = ⊥
  · rw [ite_eq_left hn, hn, h.evaluate_bot H, transverseTable, ite_eq_left rfl]
  rw [ite_eq_right hn]
  have ht (R : Node S) (hr : (h.cuts E).Admits N R) :
      transverseTable e ρ S i m z R =
        if Module.finrank ℝ ((h.spaces e).relative N) = 1 ∧ i ∈ R.val then z else 0 := by
    have hne : R.val ≠ S := by
      intro hs
      have heq : R = ⟨S, Set.Subset.rfl⟩ := Subtype.ext hs
      subst R
      exact hn (h.admits_unique he hr (h.admits_base E))
    have hb := (he.center_index_iff (he.twist E) E.center_le).mp E.elliptic
    have hf := (he.center_index_iff (he.twist E) (M := N.roots) (S := R.val)
      ((h.cuts E).le_center hr)).mp ((h.cuts E).elliptic hr)
    rw [transverseTable, ite_eq_right hne, LeviSpaces.relative, flat, flat,
      Interval.roots_bot, hb, hf, relativeFlat]
  split_ifs with hp
  · refine (H.coset.evaluate_congr H.admitted (g := rootTable (D := D) S i z) N ?_).trans
      (h.evaluate_rootTable he E H N hi hp.2 hp.1 z)
    intro R hr
    simp only [ht R hr, rootTable, and_iff_right hp.1]
  · apply h.evaluate_zero H
    intro R hr
    rw [ht R hr, ite_eq_right]
    exact fun hh => hp ⟨hh.1, h.subset_of_admits hr hh.2⟩

end InvariantCut

namespace RootInduction.LocalData.Auxiliary
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {A : InducedDiagram E} {L : E.LocalData A π e} {p : ℕ} [Fact p.Prime] [CharP F p]
  {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {he : InvariantFrame σ e}
  (X : L.Auxiliary.{u,x,y} hw hg hc he)

/-- It suffices to compute ordinary values on each interval. No stable
integral or endoscopic comparison is needed among the inputs. -/
def comparisonOfTransverse (i : D.I) (hi : i ∉ M) (m z : ℂ) (hm : m ≠ 0)
    (ho : ∀ N, X.remove.value N =
      (L.C.invariantCut.fixedSpaces e).transverseValue N (i ∈ N.roots) m z)
    (ht : ∀ j B, (X.induced j).value B =
      ((L.Ci j).invariantCut.fixedSpaces ((A j).frame e)).transverseValue B
        (i ∈ ((A j).nodeAt B).val) m z)
    (hl : ∀ N hn R hr B,
      let Y := L.lowerModel hw hg hc N R hr
      (X.lower N hn R hr).value B =
        (Y.C.invariantCut.fixedSpaces (Y.datum.frame e)).transverseValue B
          (i ∈ (Y.datum.nodeAt B).val) m z) :
    X.Comparison where
  values := transverseTable e ρ S i m z
  induced j B := (ht j B).trans ((A j).transverse_nodeAt e B i m z)
  lower N hn R hr B := (hl N hn R hr B).trans
    ((L.lowerModel hw hg hc N R hr).datum.transverse_nodeAt e B i m z)
  expansion N := (ho N).trans (L.C.invariantCut.evaluate_transverse he
    (L.C.invariantCut.centers L.C.leviDirections hc he) N hi m z).symm
  nonzero := by rw [ho, LeviSpaces.transverseValue, ite_eq_left rfl]; exact hm

end RootInduction.LocalData.Auxiliary
end Langlands.Endoscopy.Weighted
