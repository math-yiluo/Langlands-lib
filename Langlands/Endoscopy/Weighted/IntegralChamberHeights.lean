import Langlands.Endoscopy.Weighted.ToralValuationHeight
import Langlands.Endoscopy.Weighted.GlobalPlaceWeight
import Langlands.Endoscopy.Weighted.LatticeTruncation

/-! # Integral cocharacter lifts for place heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard InvariantFrame InvariantCut GroupScheme GMFamily
open scoped ValuativeRel
universe u v w x y z t
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {D : BasedDatum} {Γ : Type v} [Group Γ]
  {σ : Γ →* D.datum.Aut} {M : Set D.I} {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace HeightBlock

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup Y] {a : Submodule ℝ E}

/-- Further project integral height coordinates along the centre of a face. -/
def faceVector (φ : Y →ₗ[ℤ] a) (L : Submodule ℝ E) : Y →ₗ[ℤ] ↥(a ⊓ Lᗮ) :=
  (((a ⊓ Lᗮ).orthogonalProjectionOnto.toLinearMap.comp a.subtype).restrictScalars ℤ).comp φ

theorem integralBase_of_lift {B : HeightBlock.{_,x,y} a} {φ : Y →ₗ[ℤ] a}
    (hB : ∀ c t P, ∃ y, φ y = B.H c t P) {R : Finset E} (P : parabolics R a)
    (L : Submodule ℝ E) : B.IntegralBase P L (faceVector φ L).range.toAddSubgroup := by
  intro c t
  obtain ⟨y, hy⟩ := hB c t P.val
  exact ⟨y, congrArg (fun v : a => (a ⊓ Lᗮ).orthogonalProjectionOnto v.val) hy⟩

end HeightBlock

namespace InvariantCut

/-- An integral cocharacter projected to the fixed Levi flat. -/
def heightVector (e : V ≃ₗ[ℝ] RealCocharacters D) (σ : Γ →* D.datum.Aut) (M : Set D.I) :
    D.Y →ₗ[ℤ] inside e σ M where
  toFun y := insidePoint e σ M ((fixedFlat e σ M).orthogonalProjectionOnto (vector e y))
  map_add' y y' := by
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (fixedFlat e σ M).starProjection (map_add (vector e) y y')).trans
      (map_add _ _ _)
  map_smul' n y := by
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (fixedFlat e σ M).starProjection (map_zsmul (vector e) n y)).trans
      (map_zsmul _ _ _)

theorem globalHeight_heightVector {Δ : Type*} [Group Δ] (f : Δ →* Γ) (y : D.Y) :
    globalHeight e f σ M (heightVector e (σ.comp f) M y) = heightVector e σ M y := by
  apply Subtype.ext
  apply Subtype.ext
  exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (fixedFlat_le_along e f σ M)) (vector e y)

/-- All chamber values, including the extension away from chambers, lift to
integral cocharacters. -/
def IntegralHeights (B : HeightBlock.{w,x,y} (inside e σ M)) : Prop :=
  ∀ c t P, ∃ y : D.Y, heightVector e σ M y = B.H c t P

variable {B : HeightBlock.{w,x,y} (inside e σ M)}

theorem IntegralHeights.product {A : HeightBlock.{w,z,t} (inside e σ M)}
    (hB : IntegralHeights B) (hA : IntegralHeights A) : IntegralHeights (B.product A) := by
  intro c t P
  obtain ⟨y, hy⟩ := hB c.1 t.1 P
  obtain ⟨z, hz⟩ := hA c.2 t.2 P
  exact ⟨y + z, (map_add _ _ _).trans (congrArg₂ (· + ·) hy hz)⟩

theorem IntegralHeights.restrict {Δ : Type*} [Group Δ] (h : InvariantCut σ M) (f : Δ →* Γ)
    (d : ℕ) {A : HeightBlock.{w,x,y} (inside e (σ.comp f) M)} (hA : IntegralHeights A) :
    IntegralHeights ((h.decompositionRestriction e f).block d A) := by
  intro c t P
  obtain ⟨y, hy⟩ := hA c t ((h.decompositionRestriction e f).chamber P)
  refine ⟨d • y, ?_⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [ChamberRestriction.block, ChamberRestriction.heights, ← hy]
  exact congrArg ((d : ℝ) • ·) (globalHeight_heightVector f y).symm

theorem IntegralHeights.integralBase (hB : IntegralHeights B) {R : Finset (ambient e σ)}
    (P : parabolics R (inside e σ M)) (L : Submodule ℝ (ambient e σ)) :
    B.IntegralBase P L (HeightBlock.faceVector (heightVector e σ M) L).range.toAddSubgroup :=
  HeightBlock.integralBase_of_lift hB P L

end InvariantCut

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Finite Γ] {π : UnramifiedQuotient F Γ} {C : LocalLevi π σ M} (U : LocalLieFamily C e)

theorem exists_heightVector (he : InvariantFrame σ e) (m : rationalPoints C.M) :
    ∃ y : D.Y, heightVector e σ M y = insidePoint e σ M
      (LeviHeight.lift C.P C.L σ e U.height (valuationHeight C.M m)) := by
  obtain ⟨y, hy⟩ := C.exists_cocharacter_valuationHeight m
  refine ⟨y, congrArg (insidePoint e σ M) ?_⟩
  apply U.height.injective
  apply AddMonoidHom.ext
  intro χ
  rw [LeviHeight.eval_projection C.P C.L π.proj π.surj C.levi.action he, eval_vector, hy]
  exact (LeviHeight.lift_apply C.P C.L σ e U.height (valuationHeight C.M m) χ).symm

theorem integralHeights_localBlock (he : InvariantFrame σ e) (b : RegularParameter π σ M)
    (χ : LeviClasses (U.y b) → ℂ) : IntegralHeights (U.localBlock b χ) := by
  intro c t P
  change ∃ y : D.Y, heightVector e σ M y = U.chamberHeight (C.chamberEquiv e) t.out P
  unfold chamberHeight
  split
  · unfold LocalParabolic.height
    exact U.exists_heightVector he _
  · exact ⟨0, map_zero _⟩

omit [Finite Γ] in
theorem integralHeights_globalBlock {Δ : Type*} [Group Δ] [Finite Δ]
    {δ : UnramifiedQuotient F Δ} (h : InvariantCut σ M) (f : Δ →* Γ) (d : ℕ)
    {A : LocalLevi δ (σ.comp f) M} (W : LocalLieFamily A e) (he : InvariantFrame σ e)
    (b : RegularParameter δ (σ.comp f) M) (χ : LeviClasses (W.y b) → ℂ) :
    IntegralHeights (W.globalBlock h f d b χ) :=
  IntegralHeights.restrict h f d (W.integralHeights_localBlock (he.along f) b χ)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
