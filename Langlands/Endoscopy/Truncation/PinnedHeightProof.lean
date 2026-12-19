import Langlands.Endoscopy.Truncation.PinnedHeight
import Langlands.Global.ArthurTruncationRadicalInvariance
import Langlands.Global.AdelicGLSiegelShape
import Langlands.Group.GL.SingletonBlocks

/-! # The minimal height under pinned inverse transpose -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix NNReal

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear GroupScheme.RealTorusSpace
open Global Global.AdelicGroupPoints Global.GeneralLinearGroupPoints
open Global.GeneralLinearStandardFamily Global.ArthurTruncation Global.ArthurParabolicSpaces
open Global.PrimitiveAdelicHeight (diagonalUnit IsUnitriangular isUnitriangular_mul_diagonal
  isUpperTriangular_inv)
open Langlands.GeneralLinear (BlockShape)
open Aubert.General.RationalPointFamily.GL

universe u

set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "iD" => diagonalTorus (Fin n) (CommRingCat.of F)
local notation "ν₀" => upperCocharacter F n
local notation "htor" => isMaximalSplitTorus_diagonalTorus (n := Fin n) F
local notation "P₀" => Standard.parabolicHom iD ν₀ ∅
local notation "U₀" => Standard.unipotentHom iD ν₀ ∅

private local instance glAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance glFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

omit [NumberField F] in
private theorem singleton_roots_empty : blockSimpleRoots F (BlockShape.singletons n) = ∅ := by
  have h : (BlockShape.singletons n).uncuts = ∅ := by
    rw [← Finset.card_eq_zero, BlockShape.uncuts_card, BlockShape.singletons_length, Nat.sub_self]
  simp [blockSimpleRoots, h]

private theorem upper_of_minimal (q : AdelicGroupPoints F (Standard.parabolicScheme iD ν₀ ∅)) :
    (adelicEquiv F n (map F _ GLG P₀ q)).val.IsUpperTriangular := by
  have h := mem_range_map_p_blockIndex_iff (BlockShape.singletons n) (map F _ GLG P₀ q)
  rw [BlockShape.singletons_mem_parabolic_iff] at h
  apply h.mp
  change map F _ GLG P₀ q ∈ (map F _ GLG
    (Standard.parabolicHom iD ν₀ (blockSimpleRoots F (BlockShape.singletons n)))).toMonoidHom.range
  rw [singleton_roots_empty]
  exact ⟨q, rfl⟩

private theorem radical_of_unitriangular (x : AdelicGroupPoints F GLG)
    (hx : IsUnitriangular (adelicEquiv F n x).val) :
    x ∈ AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range U₀) := by
  have h := mem_adelicPoints_unipotent_blockIndex_iff (BlockShape.singletons n) x
  rw [BlockShape.singletons_unipotentSubgroup] at h
  have hu := h.mpr hx
  let J := blockSimpleRoots F (BlockShape.singletons n)
  change x ∈ AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range
    (Standard.unipotentToParabolic iD ν₀ J ≫ Standard.parabolicHom iD ν₀ J)) at hu
  rw [Standard.unipotentToParabolic_comp, show J = ∅ from singleton_roots_empty F n] at hu
  exact hu

private def torusPoint (d : Fin n → (Adeles F)ˣ) : AdelicGroupPoints F (𝔻).toGrp :=
  affineTorusPoint (R := CommRingCat.of F) (fun j : ULift.{u} (Fin n) => d j.down)

private theorem matrix_torusPoint (d : Fin n → (Adeles F)ˣ) :
    adelicEquiv F n (map F _ GLG iD (torusPoint F n d)) =
      diagonalTorusUnits (Fin n) (Adeles F) (fun j : ULift.{u} (Fin n) => d j.down) := by
  have h := affinePointsEquiv_comp_diagonalTorus (R := CommRingCat.of F)
    (A := Adeles F) (n := Fin n) (affineTorusPoint (fun j => d j.down))
  rw [torusCoords_affineTorusPoint] at h
  exact h

private theorem torusPoint_value (d : Fin n → (Adeles F)ˣ) (χ : characterLattice 𝔻) :
    Lie.characterValue (A := Adeles F) χ (torusPoint F n d) =
      ∏ j, d j ^ characterCoordEquiv (Fin n) F χ j := by
  let c := splitTorus.characterLatticeEquiv F (ULift.{u} (Fin n))
  have h := characterValue_characterLatticeEquiv_symm (k := F) (A := Adeles F)
    (c χ) (affineTorusPoint (fun j => d j.down))
  rw [torusCoords_affineTorusPoint] at h
  change Lie.characterValue (A := Adeles F) (c.symm (c χ)) (torusPoint F n d) = _ at h
  rw [c.symm_apply_apply] at h
  exact h.trans (Fintype.prod_equiv Equiv.ulift _ _ (fun _ => rfl))

variable {K : Subgroup (AdelicGroupPoints F (groupScheme (Fin n) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (diagonalTorus (Fin n) (CommRingCat.of F))
    (upperCocharacter F n) ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (diagonalTorus (Fin n) (CommRingCat.of F))
    (upperCocharacter F n) ∅))

local notation "H₀" => height htor hK hρ

/-- Stripping the diagonal on the right leaves an element of the actual minimal radical. -/
private theorem height_upper (x : AdelicGroupPoints F GLG)
    (hx : (adelicEquiv F n x).val.IsUpperTriangular) (d : Fin n → (Adeles F)ˣ)
    (hd : ∀ j, (adelicEquiv F n x).val j j = d j) :
    H₀ x = H₀ (map F _ GLG iD (torusPoint F n d)) := by
  let a := map F _ GLG iD (torusPoint F n d)
  have hu : IsUnitriangular (adelicEquiv F n (x * a⁻¹)).val := by
    rw [map_mul, map_inv, show adelicEquiv F n a = _ from matrix_torusPoint F n d]
    exact isUnitriangular_mul_diagonal hx d hd
  have hr := radical_of_unitriangular F n _ hu
  have h := Idempotence.height_radical_mul (isConnectedReductive_generalLinear F (Fin n))
    htor (upperCocharacter_generic F n) hK hρ (Set.empty_subset _)
    ⟨x * a⁻¹, hr⟩ a
  change H₀ (x * a⁻¹ * a) = H₀ a at h
  rwa [inv_mul_cancel_right] at h

/-- On an upper triangular point the height paired with a character is the log norm
of the monomial in the diagonal ideles. -/
private theorem eval_height_upper (x : AdelicGroupPoints F GLG)
    (hx : (adelicEquiv F n x).val.IsUpperTriangular) (d : Fin n → (Adeles F)ˣ)
    (hd : ∀ j, (adelicEquiv F n x).val j j = d j) (χ : characterLattice 𝔻) :
    eval 𝔻 χ (H₀ x) = Real.log ((IdeleAbsoluteValue.full F
      (∏ j, d j ^ characterCoordEquiv (Fin n) F χ j) : ℝ≥0) : ℝ) := by
  rw [height_upper F n hK hρ x hx d hd, eval_height_torus, realParameterPairing_tmul,
    one_mul, ← torusPoint_value]
  rfl

private theorem height_pinned_upper (e : GLG ≅ GLG) (he : IsPinned e)
    (x : AdelicGroupPoints F GLG) (hx : (adelicEquiv F n x).val.IsUpperTriangular) :
    H₀ (adelicPointsIso F e x) = reverseParameter F n (H₀ x) := by
  let d := diagonalUnit (adelicEquiv F n x) hx
  have hy : (adelicEquiv F n (adelicPointsIso F e x)).val.IsUpperTriangular := by
    intro i j hji
    have hij : ((adelicEquiv F n x)⁻¹).val j.rev i.rev = 0 :=
      isUpperTriangular_inv hx (Fin.rev_lt_rev.mpr hji)
    rw [adelicPointsIso_pinned F n e he, map_inv, hij, mul_zero, zero_mul]
  have hd (j : Fin n) : (adelicEquiv F n (adelicPointsIso F e x)).val j j =
      ((d j.rev)⁻¹ : (Adeles F)ˣ) := by
    rw [adelicPointsIso_pinned F n e he, map_inv, mul_right_comm,
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    rfl
  apply parameter_ext F n
  intro χ
  have h := eval_reverseParameter F n (reverseCharacter F n χ) (H₀ x)
  rw [reverseCharacter_twice] at h
  rw [h, eval_height_upper F n hK hρ _ hy (fun j => (d j.rev)⁻¹) hd,
    eval_height_upper F n hK hρ x hx d (fun _ => rfl)]
  have hp : (∏ j, (d j.rev)⁻¹ ^ characterCoordEquiv (Fin n) F χ j) =
      ∏ j, d j ^ characterCoordEquiv (Fin n) F (reverseCharacter F n χ) j := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
    change (d j.rev)⁻¹ ^ characterCoordEquiv (Fin n) F χ j =
      d j.rev ^ characterCoordEquiv (Fin n) F (reverseCharacter F n χ) j.rev
    rw [reverseCharacter_coord, Fin.rev_rev, zpow_neg, inv_zpow]
  rw [hp]

/-- The pinned involution intertwines the full minimal height for every stable
Iwasawa compact with negated reversal of the real cocharacter space. -/
theorem pinnedHeight : PinnedHeightStatement.{u} := by
  intro F _ _ n e he
  dsimp only
  intro K hK hρ hs x
  obtain ⟨q, k, hk, rfl⟩ := hK.exists_eq x
  rw [map_mul, height, hK.height_mul_right _ (hs k hk), height, hK.height_mul_right _ hk]
  exact height_pinned_upper F n hK hρ e he _ (upper_of_minimal F n q)

end Langlands.Endoscopy.Truncation
