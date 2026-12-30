import Langlands.Endoscopy.Weighted.FacetCorootCriterion
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.GroupScheme.Dynamic.SplitContractingSubgroup
import Langlands.GroupScheme.Dynamic.UnipotentAdjointNilpotent

/-! # Coroot displacements on rational unipotent points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie RationalLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

attribute [local instance] rootsFinite affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {N : ℕ} {W : Words I} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "V" => Additive (lieKernel C.G (SeparableClosure F))

variable {w : D.X →ₗ[ℤ] ℤ}

variable {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
  {g : rationalPoints C.G} {t : Transport R k}

local notation "extL" => lieKernelMapLinear C.G (Algebra.ofId F K)
local notation "base" => Spec (CommRingCat.of F)

variable (C) in
/-- The extension of a rational linear subspace inside the geometric Lie algebra. -/
def spread (S : Submodule F (RationalLie.Space C.G)) : Submodule K V :=
  Submodule.span K (extL '' (S : Set _))

theorem spread_mem {S : Submodule F (RationalLie.Space C.G)} {X : RationalLie.Space C.G}
    (h : X ∈ S) : extL X ∈ spread C S := Submodule.subset_span ⟨X, h, rfl⟩

open Dynamic.Affine in
theorem toral_spread (hw : C.InApartment ν w) (H : ToralPoint D K) :
    C.expand (H, 0) ∈ spread C ((Dynamic.centralizer ν).lie F) := by
  have hc := isClosedSubgroup_centralizerHom ν
  have : IsAffineHom (centralizerScheme ν).X.hom := hc.isAffineHom
  have : LocallyOfFiniteType (centralizerScheme ν).X.hom := hc.locallyOfFiniteType
  have hj := isRepresentedBy_centralizerHom ν
  refine Lie.range_targetMapLinear_le_span K (centralizerHom ν) _ ?_ ?_
  · exact (SubgroupFunctor.lie_eq_range _ F _ hj).ge
  · rw [mem_range_of_represented_iff hj, hw.mem_centralizer_iff]
    exact fun _ _ => rfl

/-- Reading one absolute root coefficient of a cocharacter weight projector. -/
theorem project_root (hw : C.InApartment ν w) {n : ℕ} (c : Lie.FiniteCoordinates C.G n)
    (a : R) (m : ℤ) (X : V) :
    part C (some a) (c.weightPart K ν m X) =
      if m = w (D.datum.root a) then part C (some a) X else 0 := by
  have hs := Lie.mem_span_range_lieKernelMapLinear C.G K X
  induction hs using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨Y, rfl⟩ := hY
    have hy : Y ∈ ⨆ l : ℤ, weightSpace ν (Gm.powerHom base l) := by
      rw [Lie.iSup_weightSpace_powerHom_eq_top]; exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun Z =>
      part C (some a) (c.weightPart K ν m (extL Z)) =
        if m = w (D.datum.root a) then part C (some a) (extL Z) else 0) hy ?_ ?_ ?_
    · intro l Z hZ
      rw [c.weightPart_lieKernelMapLinear K ν hZ]
      by_cases he : w (D.datum.root a) = l
      · rw [he]; split <;> simp
      have hz : part C (some a) (extL Z) = 0 := by
        rw [part_some, (hw.weight_support hZ).2 a he, zero_smul]
      split_ifs <;> simp [hz]
    · simp
    · intro X Y hX hY
      rw [map_add, map_add, map_add, hX, hY, map_add]
      split <;> simp
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [map_add, map_add, hX, hY, map_add]
    split <;> simp
  | smul b X _ hX =>
    rw [map_smul, map_smul, hX, map_smul]
    split <;> simp

theorem project_toral (hw : C.InApartment ν w) {n : ℕ} (c : Lie.FiniteCoordinates C.G n)
    (m : ℤ) (X : V) :
    part C none (c.weightPart K ν m X) = if m = 0 then part C none X else 0 := by
  have hs := Lie.mem_span_range_lieKernelMapLinear C.G K X
  induction hs using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨Y, rfl⟩ := hY
    have hy : Y ∈ ⨆ l : ℤ, weightSpace ν (Gm.powerHom base l) := by
      rw [Lie.iSup_weightSpace_powerHom_eq_top]; exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun Z =>
      part C none (c.weightPart K ν m (extL Z)) =
        if m = 0 then part C none (extL Z) else 0) hy ?_ ?_ ?_
    · intro l Z hZ
      rw [c.weightPart_lieKernelMapLinear K ν hZ]
      by_cases he : l = 0
      · rw [he]; split <;> simp
      have hz : part C none (extL Z) = 0 := by
        rw [part_none, (hw.weight_support hZ).1 he]; exact map_zero _
      split_ifs <;> simp [hz]
    · simp
    · intro X Y hX hY
      rw [map_add, map_add, map_add, hX, hY, map_add]
      split <;> simp
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [map_add, map_add, hX, hY, map_add]
    split <;> simp
  | smul b X _ hX =>
    rw [map_smul, map_smul, hX, map_smul]
    split <;> simp

theorem root_fixed (hw : C.InApartment ν w) {n : ℕ} (c : Lie.FiniteCoordinates C.G n)
    (a : R) : c.weightPart K ν (w (D.datum.root a)) (C.root a) = C.root a := by
  classical
  rw [← sum_part C (c.weightPart _ _ _ _)]
  conv_rhs => rw [← sum_part C (C.root a)]
  apply Finset.sum_congr rfl
  rintro (_ | b) _
  · simp [project_toral hw, part_root]
  · rw [project_root hw, part_root]
    by_cases e : b = a <;> simp [e]

local notation "pointK" g => Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G g)

theorem geometric_mem (hg : g ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _))) :
    (pointK g) ∈ (Dynamic.unipotent ν).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))) := by
  have hy : AffineWeil.sectionsCoeffEquiv F C.G g ∈ (Dynamic.unipotent ν).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) F))) :=
    (Dynamic.unipotent ν).comp_mem (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso F).hom hg
  rw [Lie.affineMap_apply]
  exact (Dynamic.unipotent ν).comp_mem _ hy

theorem diagonal (hw : C.InApartment ν w)
    (hg : g ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _))) (a : R) :
    part C (some a) (C.geometricAdjoint g (C.root a)) = C.root a := by
  classical
  let c := Lie.finiteCoordinates C.G
  have h := c.weightPart_mul_adjoint_mul_of_mem_unipotent K ν _ (geometric_mem hg)
    (w (D.datum.root a))
  have h' := DFunLike.congr_fun h (C.root a)
  rw [Module.End.mul_apply, Module.End.mul_apply, root_fixed hw] at h'
  have hh := congrArg (part C (some a)) h'
  rw [project_root hw, ite_eq_left rfl, part_root C a (some a), ite_eq_left rfl] at hh
  exact hh

theorem nilpotent (hg : g ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _))) :
    IsNilpotent (C.geometricAdjoint g - 1) := by
  have h1 := Dynamic.isNilpotent_pointMatrix_sub_one_of_mem_unipotent ν
    (Lie.adjointRepresentation (Lie.finiteCoordinates C.G)) (geometric_mem hg)
  have h2 := Dynamic.isNilpotent_affineMatrix_sub_one _ _ h1
  exact Dynamic.isNilpotent_adjoint_sub_one_of_affineMatrix (Lie.finiteCoordinates C.G) _ h2

variable (C) in
/-- Each coordinate is read on its own coroot tangent. -/
def vector (g : rationalPoints C.G) : V :=
  (2 : K)⁻¹ • ∑ a : R, part C (some a) (diff C (C.geometricAdjoint g) (toralCoroot K a))

variable (C) in
theorem part_vector (g : rationalPoints C.G) (b : R) :
    part C (some b) (vector C g) =
      (2 : K)⁻¹ • part C (some b) (diff C (C.geometricAdjoint g) (toralCoroot K b)) := by
  classical
  rw [vector, map_smul, map_sum, Finset.sum_eq_single b]
  · rw [part_some C b (diff _ _ _), map_smul, part_root, ite_eq_left rfl]
  · intro a _ ha
    rw [part_some C a (diff _ _ _), map_smul, part_root, ite_eq_right (by simp [Ne.symm ha]), smul_zero]
  · simp

variable (C) in
theorem part_vector_none (g : rationalPoints C.G) :
    part C none (vector C g) = 0 := by
  classical
  rw [vector, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  intro a _
  rw [part_some C a (diff _ _ _), map_smul, part_root, ite_eq_right (by simp), smul_zero]

/-- The projection commutes with the Galois permutation, including the
scalar on the root line. -/
theorem fixed_vector (ht : C.Realizes t) (g : rationalPoints C.G) (σ : Gal(K/F)) :
    σ • vector C g = vector C g := by
  classical
  obtain ⟨τ, hσ⟩ := WeightImage.exists_realizedBy B σ
  choose c hc he using ht.multiplier τ σ hσ
  have hdiff (a : R) : σ • diff C (C.geometricAdjoint g) (toralCoroot K a) =
      diff C (C.geometricAdjoint g) (toralCoroot K (t.index τ a)) := by
    change σ • (adjoint C.G K (pointK g) (C.expand (toralCoroot K a, 0)) -
      C.expand (toralCoroot K a, 0)) = _
    rw [Denominator.galois_smul_eq, map_sub, ← Denominator.galois_smul_eq,
      ← Denominator.galois_smul_eq, PositionDescent.smul_adjoint, PositionDescent.smul_rational,
      ht.tangent τ σ hσ, ht.changePoint_toralCoroot]
    rfl
  have hpart (a : R) (X : V) : σ • part C (some a) X = part C (some (t.index τ a)) (σ • X) := by
    rw [part_some, part_some, ← Denominator.rootCoord_apply C (t.index τ a),
      Denominator.rootCoord_smul C ht hσ c he, Denominator.rootCoord_apply,
      Denominator.galois_smul_eq, LinearMap.map_smulₛₗ, ← Denominator.galois_smul_eq,
      he, smul_smul]
    rfl
  rw [vector, Denominator.galois_smul_eq, LinearMap.map_smulₛₗ, map_sum, map_inv₀,
    map_ofNat]
  congr 1
  exact Fintype.sum_equiv (t.index τ) _ _ (fun a => by
    rw [← Denominator.galois_smul_eq, hpart, hdiff])

theorem bound_vector_iff (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (hw : C.InApartment ν w)
    (hg : g ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _))) (hz : valuationHeight C.G g = 0)
    (hp' : ∀ H, Positive C w (diff C (C.geometricAdjoint g) H)) :
    C.Fixes v g ↔ C.splitBound v 0 (vector C g) := by
  have hl : ∀ X Y : V, C.geometricAdjoint g ⁅X, Y⁆ = ⁅C.geometricAdjoint g X, C.geometricAdjoint g Y⁆ :=
    fun X Y => Lie.adjoint_lie K (pointK g) X Y
  rw [fixes_iff, and_iff_right hz, criterion hp hr hC hl hp' (diagonal hw hg) (nilpotent hg)]
  constructor
  · intro h
    apply bound_of_parts C
    rintro (_ | a)
    · rw [part_vector_none]; exact FixesRational.splitBound_zero _ _ _
    rw [part_vector]
    exact bound_scale _ (by rw [AddValuation.map_inv, val_two P hp hr a, neg_zero]) (h a)
  · intro h a
    have ha := bound_part C h (some a)
    rw [part_vector] at ha
    exact bound_cancel (by rw [AddValuation.map_inv, val_two P hp hr a, neg_zero]) ha

end Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest
