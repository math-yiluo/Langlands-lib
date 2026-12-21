import Langlands.Endoscopy.Weighted.LocalRadicalCharacter
import Langlands.Endoscopy.Weighted.LocalChamberWall
import Langlands.GroupScheme.Torus.GeometricRootProfiles
import Langlands.LinearAlgebra.GMFamilyWallWeights

/-! # Positivity of the negative local Iwasawa heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily InvariantCut Classical
open scoped ValuativeRel RealInnerProductSpace CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)

local notation "R" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

namespace LocalLevi
local notation "K" => SeparableClosure F
local notation "b" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange b
local notation "Ts" => Functor.obj (CommGroupScheme.baseChange b) C.P.torus

/-- Retain the dimension of each absolute weight space before restricting the root. -/
def rootMultiplicity (i : D.I) : ℕ :=
  Module.finrank K (weightSpace (T := Ts) ((B).map (C.P.inclusion ≫ C.i))
    (C.L.weight (D.datum.root i)))

theorem rootMultiplicity_pos (i : D.I) : 0 < C.rootMultiplicity i := by
  let : IsAffineHom ((B).obj C.G).X.hom := C.Q.isConnectedReductive.isAffineHom
  let : Smooth ((B).obj C.G).X.hom := C.Q.isConnectedReductive.smooth
  have hr : C.L.weight (D.datum.root i) ∈ roots (T := Ts) ((B).map (C.P.inclusion ≫ C.i)) := by
    rw [C.ambient_roots]
    exact ⟨i, rfl⟩
  exact Nat.pos_of_ne_zero ((mem_roots_iff_finrank_ne_zero _ _).mp hr).2

namespace RadicalModel
variable {C e}

private theorem restrict_sum [Fintype D.I] {a : Fin (C.parabolics.n + 1)} (W : C.RadicalModel a) :
    LeviHeight.restrict C.P C.L W.det = ∑ i : D.I,
      if 0 < (C.direction (C.chartVector a)).z (D.datum.root i) then
        C.rootMultiplicity i • D.datum.root i else 0 := by
  let : IsAffineHom ((B).obj C.G).X.hom := C.Q.isConnectedReductive.isAffineHom
  let : Smooth ((B).obj C.G).X.hom := C.Q.isConnectedReductive.smooth
  let f : D.I → characterLattice Ts := fun i => C.L.weight (D.datum.root i)
  have hf : Function.Injective f := C.L.weight.injective.comp D.datum.root.injective
  apply C.L.weight.injective
  rw [W.restrict_det, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image f),
    Finset.sum_image hf.injOn, map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [finsum_eq_if, C.direction_apply, apply_ite C.L.weight, map_zero, map_nsmul,
      natCast_zsmul]
    rfl
  · intro α hα
    change (∑ᶠ _ : 0 < latticePairing Ts α (cocharacterLattice.baseChange b C.P.torus
      (C.chartVector a)), (Module.finrank K (weightSpace ((B).map (C.P.inclusion ≫ C.i)) α) : ℤ) • α) ≠ 0 at hα
    rw [finsum_eq_if] at hα
    have hr : α ∈ roots (T := Ts) ((B).map (C.P.inclusion ≫ C.i)) := by
      rw [mem_roots_iff_finrank_ne_zero]
      exact ⟨fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
    rw [C.ambient_roots] at hr
    obtain ⟨i, rfl⟩ := hr
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- Evaluation of the determinant on the fixed Levi space. -/
def form (e : V ≃ₗ[ℝ] RealCocharacters D) {a : Fin (C.parabolics.n + 1)}
    (W : C.RadicalModel a) : A →ₗ[ℝ] ℝ where
  toFun x := e x.val.val (ratMap D.X (LeviHeight.restrict C.P C.L W.det))
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem form_eq_sum [Fintype D.I] (P : GMFamily.parabolics R A) (W : C.RadicalModel (C.chamberEquiv e P))
    (x : A) : W.form e x = ∑ i : D.I, if relativeRoot e ρ i ∈ P.val then
      (C.rootMultiplicity i : ℝ) * ⟪relativeRoot e ρ i, x.val⟫ else 0 := by
  change e x.val.val (ratMap D.X (LeviHeight.restrict C.P C.L W.det)) = _
  rw [W.restrict_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : relativeRoot e ρ i ∈ P.val ↔
      0 < (C.direction (C.chartVector (C.chamberEquiv e P))).z (D.datum.root i) := by
    rw [← (C.direction (C.chartVector (C.chamberEquiv e P))).mem_positive e (Set.mem_univ i)]
    exact (congrArg (fun Q : GMFamily.parabolics R A => relativeRoot e ρ i ∈ Q.val)
      (C.chamber_equiv_apply e P)).symm.to_iff
  simp only [hp, inner_relativeRoot]
  split <;> simp [nsmul_eq_mul]

/-- The difference of the two determinants takes a strictly positive value on the normal. -/
theorem form_lt {P Q : GMFamily.parabolics R A} {v : A} (hv : IsAdjacentAlong R A P.val Q.val v)
    (W : C.RadicalModel (C.chamberEquiv e P)) (Z : C.RadicalModel (C.chamberEquiv e Q)) :
    Z.form e v < W.form e v := by
  let := Fintype.ofFinite D.I
  rw [W.form_eq_sum P, Z.form_eq_sum Q]
  have hs (i : D.I) (h : ¬(relativeRoot e ρ i ∈ P.val ↔ relativeRoot e ρ i ∈ Q.val)) :
      (if relativeRoot e ρ i ∈ Q.val then
        (C.rootMultiplicity i : ℝ) * ⟪relativeRoot e ρ i, v.val⟫ else 0) <
      (if relativeRoot e ρ i ∈ P.val then
        (C.rootMultiplicity i : ℝ) * ⟪relativeRoot e ρ i, v.val⟫ else 0) := by
    have hm : 0 < (C.rootMultiplicity i : ℝ) := by exact_mod_cast C.rootMultiplicity_pos i
    by_cases hp : relativeRoot e ρ i ∈ P.val
    · have hq : relativeRoot e ρ i ∉ Q.val := fun hq => h (iff_of_true hp hq)
      rw [ite_eq_left hp, ite_eq_right hq]
      exact mul_pos hm (ChamberWall.changed_pos P.property hv hp hq)
    · have hq : relativeRoot e ρ i ∈ Q.val := by by_contra hq; exact h (iff_of_false hp hq)
      have hn := ChamberWall.changed_pos Q.property hv.symm hq hp
      rw [Submodule.coe_neg, inner_neg_right, neg_pos] at hn
      rw [ite_eq_right hp, ite_eq_left hq]
      exact mul_neg_of_pos_of_neg hm hn
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : relativeRoot e ρ i ∈ P.val ↔ relativeRoot e ρ i ∈ Q.val
    · simp only [hi, le_refl]
    exact (hs i hi).le
  · suffices ∃ i, ¬(relativeRoot e ρ i ∈ P.val ↔ relativeRoot e ρ i ∈ Q.val) by
      obtain ⟨i, hi⟩ := this
      exact ⟨i, Finset.mem_univ _, hs i hi⟩
    by_contra! h
    apply adjacentAlong_ne P.property hv
    ext r
    by_cases hr : r ∈ R
    · obtain ⟨i, -, rfl⟩ := (mem_relativeRoots e).mp hr
      exact h i
    obtain ⟨x, -, hp⟩ := mem_parabolics_iff.mp P.property
    obtain ⟨y, -, hq⟩ := mem_parabolics_iff.mp Q.property
    simp [hp, hq, hr]

end RadicalModel
end LocalLevi

namespace LocalLieFamily
variable {C e} (U : LocalLieFamily C e)
local notation "Y" => U.chamberHeight (C.chamberEquiv e)

theorem form_sub_nonneg (hc : C.Integral) (P Q : GMFamily.parabolics R A)
    (W : C.RadicalModel (C.chamberEquiv e P)) (g : rationalPoints C.G) :
    0 ≤ W.form e ((-Y g) P.val - (-Y g) Q.val) := by
  obtain ⟨n, hn, hd⟩ := U.exists_neg_chamberHeight_sub P Q g
  rw [hd, map_neg, neg_nonneg, U.chamberHeight_apply]
  let y := (C.parabolics.chart (C.chamberEquiv e P)).height n
  change e (LeviHeight.lift C.P C.L ρ e U.height y).val
    (ratMap D.X (LeviHeight.restrict C.P C.L W.det)) ≤ 0
  rw [LeviHeight.lift_apply]
  exact W.height_nonpos hc (C.chamberEquiv e Q) hn

/-- The negative chart heights are a positive orthogonal family. -/
theorem positive_chamberHeight (hc : C.Integral) (hd : LeviDirections ρ S)
    (he : InvariantFrame ρ e) (g : rationalPoints C.G) :
    IsPositiveOrthogonalSet R A (-Y g) := by
  intro p hp q hq v hv
  let P : GMFamily.parabolics R A := ⟨p, hp⟩
  let Q : GMFamily.parabolics R A := ⟨q, hq⟩
  obtain ⟨n, hn, h⟩ := U.exists_neg_chamberHeight_sub P Q g
  obtain ⟨t, ht⟩ := U.exists_neg_chamberHeight_smul hc hd he P Q v hv hn
  have eq := h.trans ht
  obtain ⟨W⟩ := C.nonempty_radicalModel (C.chamberEquiv e P)
  obtain ⟨Z⟩ := C.nonempty_radicalModel (C.chamberEquiv e Q)
  have hP := U.form_sub_nonneg hc P Q W g
  have hQ := U.form_sub_nonneg hc Q P Z g
  rw [eq, map_smul, smul_eq_mul] at hP
  rw [← neg_sub, eq, map_neg, map_smul, smul_eq_mul, neg_nonneg] at hQ
  refine ⟨t, ?_, eq⟩
  exact nonneg_of_mul_nonneg_left (by rw [mul_sub]; exact sub_nonneg.mpr (hQ.trans hP))
    (sub_pos.mpr (LocalLevi.RadicalModel.form_lt (P := P) (Q := Q) hv W Z))

/-- Admissibility for the splitting theorem with arbitrary coefficients on the Levi classes. -/
theorem admissible_of_integral (hc : C.Integral) (hd : LeviDirections ρ S)
    (he : InvariantFrame ρ e) (x : RegularParameter π ρ S) (χ : LeviClasses (U.y x) → ℂ) :
    (U.localBlock x χ).Admissible R :=
  U.localBlock_admissible x χ (InvariantCut.isRootSet_univ hd he)
    (U.positive_chamberHeight hc hd he)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
