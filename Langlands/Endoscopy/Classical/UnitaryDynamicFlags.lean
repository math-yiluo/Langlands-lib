import Langlands.Endoscopy.Classical.UnitaryRationalTorus
import Langlands.Endoscopy.Classical.OddOrthogonalDynamicModel
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.BaseChange

/-! # Scalar extension of signed diagonal cocharacters and their dynamic subgroups -/

noncomputable section
universe u
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Algebra
open scoped TensorProduct CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.SignedUnitary
open Endoscopy.SplitBC (Family Index size)
open Endoscopy.SelfDualBlocks (IsSelfDual)
open QuasiSplitUnitary (tensorSplit tensorSplit_tmul tensorCoefficientMap
  tensorCoefficientMap_tmul scalarMap_fpqc)
open Shimura.AlgebraInvolution.SchemeModel
attribute [local instance] sectionsSAlgebra sectionsScalarTower Algebra.TensorProduct.rightAlgebra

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

/-- Splitting over the quadratic field preserves every weight in the signed basis. -/
theorem split_cocharacter {m : J → ℤ} (hm : IsSelfDual m) :
    Dynamic.baseChangeCocharacter q (diagonalCocharacter v c m) ≫ (φ).hom =
      GeneralLinear.diagonalCocharacter J B m := by
  apply hom_ext_points
  intro T x
  apply (GeneralLinear.pointsEquiv J B T).injective
  rw [GeneralLinear.pointsEquiv_diagonalCocharacter]
  change GeneralLinear.pointsEquiv J B T
      ((x ≫ (Dynamic.baseChangeCocharacter q (diagonalCocharacter v c m)).hom.hom) ≫
        (φ).hom.hom.hom) = _
  rw [splittingIso_hom_points]
  apply Units.ext
  ext i j
  rw [basePointsEquiv_apply, Dynamic.baseChangePointsEquiv_baseChangeCocharacter]
  let t := baseChangePointsEquiv q (Gm (Spec A)).toGrp T
    (x ≫ (Gm.baseChangeIso q).inv.hom.hom)
  have ht : Gm.pointsEquiv _ ((Over.map q).obj T) t = Gm.pointsEquiv _ T x :=
    Gm.baseChangeUnitsEquiv_baseChangeIso_inv _ T x
  change (tensorSplit (restrictedSections F E T) c hc
    ((matrixCoordinates v c ((Over.map q).obj T) (t ≫ (diagonalCocharacter v c m).hom.hom)).val i j)).1 = _
  rw [cocharacter_matrix v c hm, ht, GeneralLinear.coe_diagonalUnits,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · have h := tensorSplit_tmul (restrictedSections F E T) c hc (1 : E)
      ((Gm.pointsEquiv _ T x ^ m i).val : restrictedSections F E T)
    simp only [map_one] at h
    exact (congrArg Prod.fst h).trans (mul_one _)
  · exact congrArg Prod.fst (map_zero (tensorSplit (restrictedSections F E T) c hc))

/-- Coarsening the weight order enlarges the unitary parabolic on all test schemes. -/
theorem parabolic_le (hc : c ≠ AlgEquiv.refl) {m l : J → ℤ} (hm : IsSelfDual m)
    (hl : IsSelfDual l) (h : ∀ i j, l i < l j → m i < m j) :
    Dynamic.parabolic (diagonalCocharacter v c m) ≤ Dynamic.parabolic (diagonalCocharacter v c l) := by
  obtain ⟨hs, hf, hq⟩ := scalarMap_fpqc (F := F) (E := E)
  obtain ⟨hmono, he⟩ := Dynamic.Affine.isRepresentedBy_parabolicHom (diagonalCocharacter v c l)
  rw [← he]
  apply SubgroupFunctor.le_range_of_baseChange_le q
  rw [he, ← Dynamic.parabolic_baseChange, ← Dynamic.parabolic_baseChange,
    Dynamic.parabolic_eq_comap_of_iso _ (splittingIso v c hc),
    Dynamic.parabolic_eq_comap_of_iso (Dynamic.baseChangeCocharacter _ (diagonalCocharacter v c l))
      (splittingIso v c hc), split_cocharacter v c hc hm, split_cocharacter v c hc hl]
  intro T x hx
  exact Endoscopy.SelfDualBlocks.diagonal_parabolic_le B m l h T hx

section Extension

variable (F E) in
/-- The projection from the identity test over the quadratic field. -/
abbrev testMap : (Over.map q).obj T₁ ⟶ T₀ := Over.homMk q (by simp)

/-- Extension of a rational point to the quadratic field. -/
def extended (g : T₀ ⟶ (𝔾).X) : T₁ ⟶ (baseChangeGroupScheme v c).X :=
  (baseChangePointsEquiv q (𝔾) T₁).symm (testMap F E ≫ g)

theorem extended_mem {H : GroupScheme (Spec A)} {i : H ⟶ 𝔾} {P : SubgroupFunctor 𝔾}
    (hi : P.IsRepresentedBy i) (g : T₀ ⟶ (𝔾).X) :
    g ∈ P.carrier T₀ ↔ extended v c g ∈ (P.baseChange q).carrier T₁ := by
  rw [SubgroupFunctor.mem_baseChange, extended, MulEquiv.apply_symm_apply]
  refine ⟨P.comp_mem (testMap F E), ?_⟩
  obtain ⟨hs, hf, hq⟩ := scalarMap_fpqc (F := F) (E := E)
  have : EffectiveEpi (testMap F E).left := by
    change EffectiveEpi (Spec.map (CommRingCat.ofHom (algebraMap F E)))
    infer_instance
  have := hi.1
  rw [← hi.2]
  exact SubgroupFunctor.mem_range_of_comp_mem_range i (testMap F E)

/-- Extend a rational unitary point to the quadratic field and take the first
matrix under the splitting isomorphism. -/
def splitPoint (g : T₀ ⟶ (𝔾).X) : T₁ ⟶ (GeneralLinear.groupScheme J B).X :=
  extended v c g ≫ (φ).hom.hom.hom

set_option backward.isDefEq.respectTransparency false in
private theorem split_entry (x : E ⊗[F] ((algΓ A).obj T₀).unop) :
    (Scheme.ΓSpecIso B).hom ((tensorSplit (restrictedSections F E T₁) c hc
      (tensorCoefficientMap ((algΓ A).map (testMap F E)).unop.hom x)).1) =
        WeilGm.sectionTensorEquiv A E x := by
  induction x using TensorProduct.inductionOn with
  | tmul e r =>
    rw [tensorCoefficientMap_tmul, tensorSplit_tmul, WeilGm.sectionTensorEquiv_tmul]
    change (Scheme.ΓSpecIso B).hom
      ((q).appTop r * (𝟙 (Spec B) : Spec B ⟶ Spec B).appTop ((Scheme.ΓSpecIso B).inv e)) = _
    have h := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap F E))) r
    change (Scheme.ΓSpecIso B).hom ((q).appTop r) = algebraMap F E ((Scheme.ΓSpecIso A).hom r) at h
    rw [map_mul, h, Algebra.smul_def]
    simp
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

/-- The general linear matrix of the extended point is the rational matrix itself. -/
theorem splitPoint_val (g : T₀ ⟶ (𝔾).X) :
    (GeneralLinear.rationalPointsEquiv (size b n) B (splitPoint v c hc g)).val =
      rationalMatrixCoordinates v c g := by
  ext i j
  change (Scheme.ΓSpecIso B).hom ((GeneralLinear.pointsEquiv J B T₁ (splitPoint v c hc g)).val i j) = _
  rw [splitPoint, splittingIso_hom_points, basePointsEquiv_apply, extended,
    MulEquiv.apply_symm_apply, pointsEquiv_naturality, Matrix.map_apply, rationalMatrixCoordinates_apply]
  exact split_entry c hc _

theorem splitPoint_matrix (g : T₀ ⟶ (𝔾).X) :
    GeneralLinear.rationalPointsEquiv (size b n) B (splitPoint v c hc g) =
      (rationalUnitaryEquiv v c g).val :=
  Units.ext (splitPoint_val v c hc g)

/-- The first matrix alone detects equality of rational unitary points. -/
theorem splitPoint_injective : Function.Injective (splitPoint v c hc) := by
  intro g h e
  apply (rationalUnitaryEquiv v c).injective
  apply Subtype.ext
  rw [← splitPoint_matrix v c hc, ← splitPoint_matrix v c hc, e]

open Endoscopy.SelfDualBlocks

include hc in
/-- The three subgroups defined by the negative of an increasing self-dual label
are the intersections with the corresponding general linear block groups. -/
theorem flag_membership {lab : J → ℤ} (hd : IsSelfDual lab) (h : Monotone lab)
    (g : T₀ ⟶ (𝔾).X) :
    let χ := diagonalCocharacter v c (-lab)
    let x := (rationalUnitaryEquiv v c g).val
    (g ∈ (Dynamic.parabolic χ).carrier T₀ ↔ x ∈ (shape lab).parabolic E) ∧
    (g ∈ (Dynamic.centralizer χ).carrier T₀ ↔ x ∈ (shape lab).leviSubgroup E) ∧
    (g ∈ (Dynamic.unipotent χ).carrier T₀ ↔ x ∈ (shape lab).unipotentSubgroup E) := by
  let χ := diagonalCocharacter v c (-lab)
  have hm : IsSelfDual (-lab) := fun i => congrArg Neg.neg (hd i)
  have he : GeneralLinear.rationalPointsEquiv (size b n) B (splitPoint v c hc g) =
      (rationalUnitaryEquiv v c g).val := splitPoint_matrix v c hc g
  dsimp only
  rw [extended_mem v c (Dynamic.Affine.isRepresentedBy_parabolicHom χ),
    extended_mem v c (Dynamic.Affine.isRepresentedBy_centralizerHom χ),
    extended_mem v c (Dynamic.Affine.isRepresentedBy_unipotentHom χ),
    ← Dynamic.parabolic_baseChange, ← Dynamic.centralizer_baseChange,
    ← Dynamic.unipotent_baseChange, Dynamic.parabolic_eq_comap_of_iso _ (φ),
    Dynamic.centralizer_eq_comap_of_iso _ (φ), Dynamic.unipotent_eq_comap_of_iso _ (φ),
    split_cocharacter v c hc hm, ← he]
  exact diagonal_membership (F := E) h (splitPoint v c hc g)

end Extension

end Langlands.GroupScheme.SignedUnitary
