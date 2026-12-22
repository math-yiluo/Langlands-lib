import Langlands.Endoscopy.Weighted.LeviBlock
import Langlands.Endoscopy.Weighted.LocalHeightPositivity
import Langlands.Endoscopy.Weighted.LocalFaceIndependence

/-! # Local Lie integrals as blocks for splitting over rational Levi subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily Classical
open scoped ValuativeRel RealInnerProductSpace

universe u v w s t x y p
set_option maxRecDepth 12000

variable {Place : Type p}

namespace PlacePartition

variable (P : PlacePartition Place) {X : Type*} [Zero X] (k r w : X)

/-- Values indexed by the two parts and their union, extended by zero. -/
def assemble (W : Set Place) : X :=
  if W = P.keep then k else if W = P.remove then r else if W = P.whole then w else 0

@[simp] theorem assemble_keep : P.assemble k r w P.keep = k := ite_eq_left rfl

@[simp] theorem assemble_remove : P.assemble k r w P.remove = r := by
  have h : P.remove ≠ P.keep := by
    obtain ⟨x, hx⟩ := P.remove_nonempty
    exact fun he => Set.disjoint_left.mp P.disjoint (he ▸ hx) hx
  simp [assemble, h]

@[simp] theorem assemble_whole : P.assemble k r w P.whole = w := by
  have hk : P.whole ≠ P.keep := by
    obtain ⟨x, hx⟩ := P.remove_nonempty
    have hw : x ∈ P.whole := Or.inr hx
    exact fun he => Set.disjoint_left.mp P.disjoint (he ▸ hw) hx
  have hr : P.whole ≠ P.remove := by
    obtain ⟨x, hx⟩ := P.keep_nonempty
    have hw : x ∈ P.whole := Or.inl hx
    exact fun he => Set.disjoint_left.mp P.disjoint hx (he ▸ hw)
  simp [assemble, hk, hr]

end PlacePartition

variable {Γ : Type v} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut}
    {M : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace InvariantCut

variable (h : InvariantCut σ M) (hd : LeviDirections σ M) (he : InvariantFrame σ e)

theorem hasRows : LeviBlock.HasRows (h.fixedRow hd he ⊤) := by
  intro L Q hQ hL
  change Q ∈ faces (relativeRoots e σ Set.univ) (inside e σ M) at hQ
  obtain ⟨d, hm, rfl⟩ := faces_iff.mp hQ
  have hr := isRootSet_univ hd he
  have hf := d.faceSpace_eq e h hm (Set.subset_univ M) hr
  rw [Set.univ_inter] at hf
  have hl : L = ⟨d.zeros, hm, d.cut⟩ := (h.fixedSpaces e).injective (hL.symm.trans hf)
  subst L
  refine ⟨h.fixedRow hd he _, ?_⟩
  change relativeRoots e σ d.zeros = leviRoots (relativeRoots e σ Set.univ)
    (posSet (relativeRoots e σ Set.univ) (d.point e))
  ext r
  rw [mem_relativeRoots, mem_leviRoots_posSet hr, mem_relativeRoots]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Set.mem_univ _, rfl⟩, by
      rw [inner_relativeRoot, Direction.point_apply, Int.cast_eq_zero]
      exact hi⟩
  · rintro ⟨⟨i, _, rfl⟩, hi⟩
    rw [inner_relativeRoot, Direction.point_apply, Int.cast_eq_zero] at hi
    exact ⟨i, hi, rfl⟩

variable (P : PlacePartition Place) (B : LeviBlock.{w,s,t} (h.fixedRow hd he ⊤))
    (C : LeviBlock.{w,x,y} (h.fixedRow hd he ⊤))

/-- The measured product for the full set and the separate values on its parts. -/
def blockValues : Set Place → h.Interval → ℂ :=
  P.assemble B.value C.value (B.product C (h.hasRows hd he)).value

theorem block_splits : SplitsOn P (h.spaces e).d (h.blockValues hd he P B C) := by
  intro L
  simp only [blockValues, PlacePartition.assemble_whole, PlacePartition.assemble_keep,
    PlacePartition.assemble_remove, h.d_fixedSpaces e]
  exact B.product_value C (h.hasRows hd he) L

end InvariantCut

namespace LocalLieFamily

variable [Finite Γ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
    {C : LocalLevi π σ M} (U : LocalLieFamily C e) (hc : C.Integral)
    (hd : LeviDirections σ M) (he : InvariantFrame σ e)
    (b : RegularParameter π σ M) (χ : LeviClasses (U.y b) → ℂ)

/-- The local orbit block with arbitrary class coefficients and the
normalized values at all intermediate rational Levi subgroups. -/
def leviBlock : LeviBlock.{w,u,u} (C.invariantCut.fixedRow hd he ⊤) where
  block := U.localBlock b χ
  value := U.localLeviValue hc b χ
  admissible := U.admissible_of_integral hc hd he b χ
  descends := U.localBlock_descends hc b χ hd he

theorem leviBlock_value_top :
    (U.leviBlock hc hd he b χ).value ⊤ = U.family.value b χ :=
  (U.leviBlock hc hd he b χ).value_top.trans (U.localBlock_value b χ)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
