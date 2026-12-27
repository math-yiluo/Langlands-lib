import Langlands.Endoscopy.Weighted.PairedConvolution
import Langlands.Endoscopy.Weighted.AuxiliaryTransverse

/-! # Stable comparison of auxiliary tables for paired root data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction InvariantCut InvariantFrame Classical

universe v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] {V : Type w} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace InvariantCut
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
    {e : V ≃ₗ[ℝ] RealCocharacters D} (C : InvariantCut σ S) (he : InvariantFrame σ e)
    {L : C.Interval} {R : Node S}

include he in
theorem ne_base_of_admits (hl : L ≠ ⊥) (hr : (C.cuts (trivial h)).Admits L R) : R.val ≠ S := by
  intro hR
  have ht : R = ⟨S, Set.Subset.rfl⟩ := Subtype.ext hR
  subst R
  exact hl (C.admits_unique he hr (C.admits_base _))

include he in
theorem transverseTable_at (hl : L ≠ ⊥) (hr : (C.cuts (trivial h)).Admits L R)
    (i : D.I) (m z : ℂ) :
    transverseTable e σ S i m z R =
      if Module.finrank ℝ ((C.spaces e).relative L) = 1 ∧ i ∈ R.val then z else 0 := by
  have hf := (he.center_index_iff he (M := L.roots) (S := R.val)
    ((C.cuts (trivial h)).le_center hr)).mp ((C.cuts (trivial h)).elliptic hr)
  rw [transverseTable, ite_eq_right (C.ne_base_of_admits he hl hr), LeviSpaces.relative,
    flat, flat, Interval.roots_bot, hf, relativeFlat]

private theorem admitted_subset (hr : (C.cuts (trivial h)).Admits L R) : R.val ⊆ L.roots := by
  induction hr with
  | initial ht =>
    obtain ⟨_, _, hz⟩ := ht
    rw [hz]
    exact fun _ hi => hi.1
  | step _ _ ih => exact fun _ hi => ih hi.1

end InvariantCut

namespace PairedCut
variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {e : V ≃ₗ[ℝ] RealCocharacters A} (hd : LeviDirections ρ.first M.first)
    (he : InvariantFrame ρ.first e)

namespace Table
local notation "I" => interval M hd
local notation "G₀" => hd.cut.spaces e
local notation "e₂" => e.trans (realPush ψ)

/-- The common mass at the base and zero at larger subsystems. -/
def base (M : LeviPair ρ) (m : ℂ) : Table M :=
  ⟨baseTable (D := A) M.first m, baseTable (D := B) M.second m⟩

/-- The same first moment per unit length on both sides. -/
def transverse (M : LeviPair ρ) (e : V ≃ₗ[ℝ] RealCocharacters A) (j : B.I) (m z : ℂ) : Table M :=
  ⟨transverseTable e ρ.first M.first (index ψ j) m
    (z * ‖(fixedFlat e ρ.first M.first).starProjection (vector e (A.datum.coroot (index ψ j)))‖),
   transverseTable (e.trans (realPush ψ)) ρ.second M.second j m
    (z * ‖(fixedFlat (e.trans (realPush ψ)) ρ.second M.second).starProjection
      (vector (e.trans (realPush ψ)) (B.datum.coroot j))‖)⟩

theorem mass_base (m : ℂ) : (base M m).mass hd = m := ite_eq_left rfl

theorem mass_transverse (j : B.I) (m z : ℂ) : (transverse M e j m z).mass hd = m :=
  ite_eq_left rfl

include he in
theorem matches_base (m : ℂ) : (base M m).Matches hd := by
  apply (I).matches_auxiliary (fun _ => (base M m).left) (fun _ => (base M m).right)
    (∅ : Set Bool) (E := V)
  intro L
  by_cases hl : L = ⊥
  · subst L
    refine Or.inl ⟨rfl, ?_⟩
    exact (mass_base hd m).trans (ite_eq_left (I).cuts₂.base).symm
  have hl' : iso M hd.cut L ≠ ⊥ := by
    rw [← (iso M hd.cut).map_bot]
    exact (iso M hd.cut).injective.ne hl
  have he' := (invariantFrame_realPush_iff ρ e).mp he
  refine Or.inr (Or.inl ⟨fun R hr => ?_, fun R hr => ?_⟩)
  · exact ite_eq_right (hd.cut.ne_base_of_admits he hl (h := M.levi₁) hr)
  · exact ite_eq_right ((cut₂ M hd.cut).ne_base_of_admits he' hl' (h := M.levi₂) hr)

include he in
theorem matches_transverse {j : B.I} (hj : j ∉ M.second) (m z : ℂ) :
    (transverse M e j m z).Matches hd := by
  let X := transverse M e j m z
  apply (I).matches_auxiliary (fun _ => X.left) (fun _ => X.right) (∅ : Set Bool) (E := V)
  intro L
  by_cases hl : L = ⊥
  · subst L
    refine Or.inl ⟨rfl, ?_⟩
    exact (mass_transverse hd (e := e) j m z).trans (ite_eq_left (I).cuts₂.base).symm
  have hl' : iso M hd.cut L ≠ ⊥ := by
    rw [← (iso M hd.cut).map_bot]
    exact (iso M hd.cut).injective.ne hl
  have he' := (invariantFrame_realPush_iff ρ e).mp he
  have hf : (G₀).relative L = ((cut₂ M hd.cut).spaces e₂).relative (iso M hd.cut L) := by
    rw [LeviSpaces.relative, LeviSpaces.relative, flat₂ M hd e, flat₂ M hd e, OrderIso.map_bot]
  have hbot := flat₂ M hd e ⊥
  rw [OrderIso.map_bot] at hbot
  have h₁ (R : Node M.first) (hr : (I).cuts₁.Admits L R) : X.left R =
      if Module.finrank ℝ ((G₀).relative L) = 1 ∧ index ψ j ∈ R.val then
        z * ‖PairedInterval.projectedCoroot (G₀) e (index ψ j)‖ else 0 :=
    hd.cut.transverseTable_at he hl (h := M.levi₁) hr _ _ _
  have h₂ (R : Node M.second) (hr : (I).cuts₂.Admits L R) : X.right R =
      if Module.finrank ℝ ((G₀).relative L) = 1 ∧ j ∈ R.val then
        z * ‖PairedInterval.projectedCoroot (G₀) e₂ j‖ else 0 := by
    have hx : PairedInterval.projectedCoroot (G₀) e₂ j =
        PairedInterval.projectedCoroot ((cut₂ M hd.cut).spaces e₂) e₂ j :=
      congrArg (fun H : Submodule ℝ V => H.starProjection (vector e₂ (B.datum.coroot j))) hbot
    rw [hf, hx]
    exact (cut₂ M hd.cut).transverseTable_at he' hl' (h := M.levi₂) hr _ _ _
  by_cases hp : Module.finrank ℝ ((G₀).relative L) = 1 ∧ j ∈ (I).cuts₂.roots L
  · apply (I).auxiliaryAt_coroot he hd.cut (G := G₀) (fun _ => rfl) hp.1 hp.2 hj (z := z)
    · intro R hr
      simpa only [and_iff_right hp.1] using h₁ R hr
    · intro R hr
      simpa only [and_iff_right hp.1] using h₂ R hr
  refine Or.inr (Or.inl ⟨fun R hr => ?_, fun R hr => ?_⟩)
  · refine (h₁ R hr).trans (ite_eq_right ?_)
    exact fun h => hp ⟨h.1, hd.cut.admitted_subset (h := M.levi₁) (L := L) hr h.2⟩
  · refine (h₂ R hr).trans (ite_eq_right ?_)
    exact fun h => hp ⟨h.1, (cut₂ M hd.cut).admitted_subset (h := M.levi₂)
      (L := iso M hd.cut L) hr h.2⟩

/-- The two properties needed to cancel an auxiliary block. -/
def Removable (X : Table M) : Prop := X.Matches hd ∧ X.mass hd ≠ 0

include he in
theorem removable_base (m : ℂ) (hm : m ≠ 0) : (base M m).Removable hd :=
  ⟨matches_base hd he m, (mass_base hd m).trans_ne hm⟩

include he in
theorem removable_transverse {j : B.I} (hj : j ∉ M.second) (m z : ℂ) (hm : m ≠ 0) :
    (transverse M e j m z).Removable hd :=
  ⟨matches_transverse hd he hj m z, (mass_transverse hd j m z).trans_ne hm⟩

include he in
theorem removable_product {X Y : Table M} (hx : X.Removable hd) (hy : Y.Removable hd) :
    (X.product Y hd e).Removable hd :=
  ⟨X.matches_product Y hd he hx.1 hy.1, (X.mass_product Y hd he).trans_ne (mul_ne_zero hx.2 hy.2)⟩

/-- Multiply in list order, with the mass-one point for an empty list. -/
def productList (e : V ≃ₗ[ℝ] RealCocharacters A) : List (Table M) → Table M
  | [] => base M 1
  | [X] => X
  | X :: Y :: Ys => X.product (productList e (Y :: Ys)) hd e

include he in
theorem removable_productList (Xs : List (Table M)) (hs : ∀ X ∈ Xs, X.Removable hd) :
    (productList hd e Xs).Removable hd := by
  induction Xs with
  | nil => exact removable_base hd he 1 one_ne_zero
  | cons X Xs ih =>
    have hx := hs X List.mem_cons_self
    have ht := ih fun Y hy => hs Y (List.mem_cons_of_mem _ hy)
    cases Xs with
    | nil => exact hx
    | cons Y Ys => exact removable_product hd he hx ht

end Table
end PairedCut
end Langlands.Endoscopy.Weighted
