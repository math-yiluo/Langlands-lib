import Langlands.Endoscopy.Classical.UnitaryRegularCentralizer
import Langlands.GroupScheme.Torus.CompleteLocalDeformation.CoverDescent
import Langlands.GroupScheme.Derived.SplitTorusCommutators

/-! # Maximality of the split diagonal of a signed unitary group -/

noncomputable section
universe u
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Algebra
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SignedUnitary
open Endoscopy.SplitBC (Family Index size)
open Endoscopy.SelfDualBlocks (IsSelfDual)
open QuasiSplitUnitary (scalarMap_fpqc)
open Shimura.AlgebraInvolution.SchemeModel

variable {b : Family} {n : ℕ} {F E : Type u} [Field F] [Field E] [Algebra F E]
    [IsQuadraticExtension F E] {κ : Type u} [Fintype κ]
    (v : Module.Basis κ F (Matrix (Index b n) (Index b n) E))
    (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl)
local notation "A" => CommRingCat.of F
local notation "B" => CommRingCat.of E
local notation "q" => scalarBaseMap F E
local notation "𝔾" => groupScheme v c
local notation "φ" => splittingIso v c hc
local notation "T₀" => Over.mk (𝟙 (Spec A))
local notation "T₁" => Over.mk (𝟙 (Spec B))
local notation "J" => Index b n

variable (F E) in
/-- Extend a multiplicative parameter to the quadratic field in section coordinates. -/
def extendParameter
    (t : T₀ ⟶ (Gm (Spec A)).X) : T₁ ⟶ (Gm (Spec B)).X :=
  (Gm.pointsEquiv _ T₁).symm (Gm.pointsEquiv (Spec A) ((Over.map q).obj T₁) (testMap F E ≫ t))

set_option backward.isDefEq.respectTransparency false in
theorem splitPoint_cocharacter (coch : (Gm (Spec A)).toGrp ⟶ 𝔾)
    (t : T₀ ⟶ (Gm (Spec A)).X) :
    splitPoint v c hc (t ≫ coch.hom.hom) = extendParameter F E t ≫
      (Dynamic.baseChangeCocharacter q coch ≫ (φ).hom).hom.hom := by
  let y := extendParameter F E t
  have h : baseChangePointsEquiv q (Gm (Spec A)).toGrp T₁
      (y ≫ (Gm.baseChangeIso q).inv.hom.hom) = testMap F E ≫ t := by
    apply (Gm.pointsEquiv _ ((Over.map q).obj T₁)).injective
    exact (Gm.baseChangeUnitsEquiv_baseChangeIso_inv q T₁ y).trans
      ((Gm.pointsEquiv _ T₁).apply_symm_apply _)
  rw [splitPoint, Grp.comp_hom_hom, ← Category.assoc]
  congr 1
  apply (baseChangePointsEquiv q (𝔾) T₁).injective
  rw [extended, MulEquiv.apply_symm_apply, Dynamic.baseChangePointsEquiv_baseChangeCocharacter,
    h, Category.assoc]

theorem rationalMatrix_of_split (coch : (Gm (Spec A)).toGrp ⟶ 𝔾) {m : J → ℤ}
    (hm : Dynamic.baseChangeCocharacter q coch ≫ (φ).hom = GeneralLinear.diagonalCocharacter J B m)
    (t : T₀ ⟶ (Gm (Spec A)).X) :
    rationalMatrixCoordinates v c (t ≫ coch.hom.hom) =
      Matrix.diagonal (fun i => algebraMap F E ((Gm.affinePointsEquiv (𝟙 (Spec A)) t ^ m i).val)) := by
  rw [← splitPoint_val v c hc, splitPoint_cocharacter, hm]
  ext i j
  change (Scheme.ΓSpecIso B).hom ((GeneralLinear.pointsEquiv J B T₁
    (extendParameter F E t ≫ (GeneralLinear.diagonalCocharacter J B m).hom.hom)).val i j) = _
  rw [GeneralLinear.pointsEquiv_diagonalCocharacter, GeneralLinear.coe_diagonalUnits,
    extendParameter, MulEquiv.apply_symm_apply, Gm.pointsEquiv_naturality,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · rw [← map_zpow]
    let r := (Gm.pointsEquiv _ T₀ t ^ m i).val
    have h := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap F E))) r
    change (Scheme.ΓSpecIso B).hom ((q).appTop r) = algebraMap F E ((Scheme.ΓSpecIso A).hom r) at h
    refine h.trans ?_
    let f := Units.map (Scheme.ΓSpecIso A).hom.hom.toMonoidHom
    change algebraMap F E (f (Gm.pointsEquiv _ T₀ t ^ m i)).val =
      algebraMap F E (f (Gm.pointsEquiv _ T₀ t) ^ m i).val
    rw [map_zpow]
  · exact map_zero _

variable [CharZero F]

include hc in
theorem weights_selfDual (coch : (Gm (Spec A)).toGrp ⟶ 𝔾) {m : J → ℤ}
    (hm : Dynamic.baseChangeCocharacter q coch ≫ (φ).hom = GeneralLinear.diagonalCocharacter J B m) :
    IsSelfDual m := by
  let t := (Gm.affinePointsEquiv (𝟙 (Spec A))).symm (Units.mk0 (2 : F) (by norm_num))
  have h := (rationalUnitaryEquiv v c (t ≫ coch.hom.hom)).property
  rw [Shimura.AlgebraInvolution.mem_unitary_iff] at h
  change rationalMatrixCoordinates v c (t ≫ coch.hom.hom) * adjoint c
    (rationalMatrixCoordinates v c (t ≫ coch.hom.hom)) = 1 at h
  rw [rationalMatrix_of_split v c hc coch hm] at h
  intro i
  have hi := congrArg (fun M => M i i) h
  dsimp only at hi
  rw [Matrix.diagonal_mul, adjoint, Matrix.of_apply, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    AlgEquiv.commutes, ← map_mul, ← map_one (algebraMap F E)] at hi
  have he := (algebraMap F E).injective hi
  simp only [t, MulEquiv.apply_symm_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0] at he
  have hz : (2 : ℚ) ^ m i * 2 ^ m i.rev = 1 := by
    apply (Rat.cast_injective (α := F))
    push_cast
    exact he
  rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_zero (2 : ℚ)] at hz
  have heq := zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num) hz
  omega

local notation "χ" => diagonalCocharacter v c (regular (size b n))
local notation "i₀" => diagonalTorus v c

include hc in
/-- All cocharacters in the regular centralizer already factor through the split diagonal. -/
theorem cocharacter_range_le (coch : (Gm (Spec A)).toGrp ⟶ 𝔾)
    (h : SubgroupFunctor.range coch ≤ Dynamic.centralizer χ) :
    SubgroupFunctor.range coch ≤ SubgroupFunctor.range i₀ := by
  obtain ⟨m, hm⟩ := exists_split_weights v c hc coch h
  have hd := weights_selfDual v c hc coch hm
  have eq : coch = diagonalCocharacter v c m := by
    obtain ⟨hs, hf, hq⟩ := scalarMap_fpqc (F := F) (E := E)
    apply CompleteLocalDeformation.baseChange_map_injective q
    apply (cancel_epi (Gm.baseChangeIso q).inv).mp
    apply (cancel_mono (φ).hom).mp
    exact hm.trans (split_cocharacter v c hc hd).symm
  rw [eq]
  exact SubgroupFunctor.range_comp_le _ _

omit [CharZero F] in
private theorem mono_closed {G H : GroupScheme (Spec A)} {i : H ⟶ G}
    (hi : IsClosedSubgroup i) : Mono i where
  right_cancellation {Z} a b h := by
    have := hi.mono_overHom
    apply Grp.hom_ext
    apply (cancel_mono i.hom.hom).mp
    exact congrArg (fun f : Z ⟶ G => f.hom.hom) h

include hc in
/-- The signed diagonal is maximal split in all ranks, including the anisotropic cases. -/
theorem isMaximalSplitTorus_diagonalTorus : IsMaximalSplitTorus i₀ := by
  have hi := isSplitSubtorus_diagonalTorus v c hc
  refine ⟨hi, ?_⟩
  intro T j hj f hf
  let a := CommGroupScheme.groupHom (weight (b := b) (n := n) F (regular (size b n)))
  have hZ : SubgroupFunctor.range j ≤ Dynamic.centralizer χ := by
    change SubgroupFunctor.range j ≤ Dynamic.centralizer (a ≫ i₀)
    rw [← hf, ← Category.assoc]
    exact range_le_centralizer_groupHom_comp j (Additive.ofMul (a ≫ f))
  have hle : SubgroupFunctor.range j ≤ SubgroupFunctor.range i₀ := by
    apply hj.1.range_le_of_cocharacters
    apply top_unique
    intro ν _ U t
    exact cocharacter_range_le v c hc (CommGroupScheme.groupHom ν ≫ j)
      ((SubgroupFunctor.range_comp_le _ j).trans hZ) U (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩)
  have rep : (SubgroupFunctor.range i₀).IsRepresentedBy i₀ := ⟨hi.2.mono_overHom, rfl⟩
  have := mono_closed hi.2
  have := mono_closed hj.2
  refine ⟨rep.liftOfLE j hle, ?_, ?_⟩
  · apply (cancel_mono i₀).mp
    rw [Category.assoc, rep.liftOfLE_comp, hf, Category.id_comp]
  · apply (cancel_mono j).mp
    rw [Category.assoc, hf, rep.liftOfLE_comp, Category.id_comp]

end Langlands.GroupScheme.SignedUnitary
