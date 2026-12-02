import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.Geometry.Building.TameDescent.WeilLieWeights
import Langlands.GroupScheme.Rational.ConnectedGroupUnirationalityReduction
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.RationalCharacterSeparation
import Langlands.GroupScheme.Torus.RootSupportBaseChange
import Langlands.GroupScheme.Torus.TorusUnirationalityProof
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Lie.TorusCentralizer

/-! # Restriction to the original split torus in tame descent -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace Langlands.Geometry.Building

section Evaluation

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (J : GroupScheme (Spec (CommRingCat.of l))) [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

local notation "W" => AffineWeil.groupScheme k l J

attribute [local instance] AffineWeil.coefficientBaseAlgebra AffineWeil.coefficientScalarTower

private theorem evaluation_of_extended_point (A : CommAlgCat.{u} (CommRingCat.of l))
    (p : (W).affinePoints (CommAlgCat.of k k)) (q : (baseChanged k l W).affinePoints A)
    (hq : (affinePointsBaseChangeMulEquiv k l A W).symm q =
      Lie.affineMap W (Algebra.ofId k A) p) :
    q ≫ (AffineWeil.evaluation k l J).hom.hom =
      Lie.affineMap J (Algebra.ofId l A) (AffineWeil.basePointsEquiv k l J p) := by
  let α : k →ₐ[k] A := Algebra.ofId k A
  have he : (AffineWeil.evaluationCoefficientMap k l A).hom.comp
      (Algebra.TensorProduct.lTensor (S := l) l α) =
      (Algebra.ofId l A).comp (Algebra.TensorProduct.rid k l l).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change (AffineWeil.evaluationCoefficientMap k l A).hom
      (a ⊗ₜ[k] algebraMap k A b) = algebraMap l A (b • a)
    rw [AffineWeil.evaluationCoefficientMap_tmul, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
    exact mul_comm _ _
  rw [AffineWeil.evaluation_affinePoints k l J A]
  change Lie.affineMap J (AffineWeil.evaluationCoefficientMap k l A).hom
    (AffineWeil.pointsEquiv k l J A ((affinePointsBaseChangeMulEquiv k l A W).symm q)) = _
  rw [hq, AffineWeil.pointsEquiv_affineMap, ← Lie.affineMap_comp, he, Lie.affineMap_comp]
  rfl

/-- Evaluation on a ground-field rational point after extending its scalars is
the rational Weil point comparison. -/
theorem weilEvaluation_rationalExtend_of_isAffine (y : rationalPoints W) :
    rationalPoints.map (AffineWeil.evaluation k l J) (rationalExtend k l W y) =
      AffineWeil.rationalPointsEquiv k l J y := by
  let A := CommAlgCat.of (CommRingCat.of l) l
  let p := rationalCoeffEquiv k W y
  let q := rationalCoeffEquiv l (baseChanged k l W) (rationalExtend k l W y)
  have he := evaluation_of_extended_point k l J A p q (by
    apply Over.OverMorphism.ext
    rw [affinePointsBaseChangeMulEquiv_symm_left]
    change (rationalCoeffEquiv l _ (rationalExtend k l W y)).left ≫ _ = _
    rw [rationalCoeffEquiv_left, rationalExtend_fst]
    change baseMap k l ≫ y.left = baseMap k l ≫ (rationalCoeffEquiv k W y).left
    rw [rationalCoeffEquiv_left])
  apply (rationalCoeffEquiv l J).injective
  rw [rationalCoeffEquiv_map]
  change q ≫ (AffineWeil.evaluation k l J).hom.hom = AffineWeil.basePointsEquiv k l J p
  rw [he]
  exact Lie.affineMap_id J (AffineWeil.basePointsEquiv k l J p)

end Evaluation

section Centralizer

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  [Infinite k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {S T Z : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => baseMap k l
local notation "B" => GroupScheme.baseChange b
local notation "C" => CommGroupScheme.baseChange b
local notation "H" => weilRestriction k l (baseChanged k l G)
local notation "ev" => weilEvaluation k l (baseChanged k l G)

omit [FiniteDimensional k l] [LocallyOfFiniteType G.X.hom] in
private theorem baseChange_hom_ext_of_isSplitTorus (hS : IsSplitTorus S.toGrp)
    {i₁ i₂ : (B).obj S.toGrp ⟶ (B).obj G}
    (h : ∀ s : rationalPoints S.toGrp,
      rationalPoints.map i₁ (rationalExtend k l S.toGrp s) =
        rationalPoints.map i₂ (rationalExtend k l S.toGrp s)) :
    i₁ = i₂ := by
  have hd := (ConnectedUnirationality.infinite_reductive_isUnirational
    torusUnirationality S.toGrp hS.isConnectedReductive).hasDenseRationalPoints
  have : IsIntegral ((B).obj S.toGrp).X.left := (hS.baseChange b).isIntegral
  have : IsAffineHom ((B).obj G).X.hom := MorphismProperty.baseChange_obj
    (P := @IsAffineHom) b G.X inferInstance
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  refine RationalCharacterSeparation.ext_of_dense_iUnion_range _ (Over.w _ |>.trans (Over.w _).symm)
    (fun s => (rationalExtend k l S.toGrp s).left)
    (RationalCharacterSeparation.dense_iUnion_range_rationalExtend k l S.toGrp hd) ?_
  intro s
  exact congrArg (fun q : rationalPoints ((B).obj G) => q.left) (h s)

private theorem evaluation_comp_torus (i : S.toGrp ⟶ G) (hS : IsSplitTorus S.toGrp)
    (w : T.toGrp ⟶ H) (c : G ⟶ H) (f : S ⟶ T)
    (h : CommGroupScheme.groupHom f ≫ w = i ≫ c)
    (hc : ∀ g, weilRationalPointsEquiv k l (baseChanged k l G) (rationalPoints.map c g) =
      rationalExtend k l G g) :
    CommGroupScheme.groupHom ((C).map f) ≫ (B).map w ≫ ev = (B).map i := by
  apply baseChange_hom_ext_of_isSplitTorus k l hS
  intro s
  change rationalPoints.map ((B).map (CommGroupScheme.groupHom f) ≫ (B).map w ≫ ev)
    (rationalExtend k l S.toGrp s) = _
  rw [← Category.assoc, ← Functor.map_comp, h, rationalPoints.map_comp_apply, ← rationalExtend_map,
    weilEvaluation_rationalExtend_of_isAffine, rationalPoints.map_comp_apply, hc, rationalExtend_map]

set_option maxHeartbeats 3500000 in
/-- The evaluated split torus factors through the extended centralizer of the
original split torus. The factorization retains the original inclusion square. -/
theorem exists_weilEvaluation_torusFactor (i : S.toGrp ⟶ G) (hS : IsSplitTorus S.toGrp)
    (w : T.toGrp ⟶ H) (c : G ⟶ H) (f : S ⟶ T)
    (h : CommGroupScheme.groupHom f ≫ w = i ≫ c)
    (hc : ∀ g, weilRationalPointsEquiv k l (baseChanged k l G) (rationalPoints.map c g) =
      rationalExtend k l G g)
    (j : Z.toGrp ⟶ G) (hj : (torusCentralizer i).IsRepresentedBy j)
    (s : S ⟶ Z) (hs : CommGroupScheme.groupHom s ≫ j = i) :
    ∃ v : (C).obj T ⟶ (C).obj Z,
      CommGroupScheme.groupHom v ≫ (B).map j = (B).map w ≫ ev ∧ (C).map f ≫ v = (C).map s := by
  let iL : ((C).obj S).toGrp ⟶ baseChanged k l G := (B).map i
  let jL : ((C).obj Z).toGrp ⟶ baseChanged k l G := (B).map j
  let wL : ((C).obj T).toGrp ⟶ baseChanged k l G := (B).map w ≫ ev
  let fL := (C).map f
  let sL := (C).map s
  have he : CommGroupScheme.groupHom fL ≫ wL = iL := evaluation_comp_torus k l i hS w c f h hc
  have hsL : CommGroupScheme.groupHom sL ≫ jL = iL := by
    change (B).map (CommGroupScheme.groupHom s) ≫ (B).map j = (B).map i
    rw [← Functor.map_comp, hs]
  have hjL : (torusCentralizer iL).IsRepresentedBy jL := by
    change (torusCentralizer (T := (C).obj S) ((B).map i)).IsRepresentedBy ((B).map j)
    rw [torusCentralizer_baseChange]
    exact hj.baseChange b
  have hle : SubgroupFunctor.range wL ≤ torusCentralizer iL :=
    range_le_torusCentralizer_of_factor iL wL (CommGroupScheme.groupHom fL) he
  let v := hjL.factorHom wL hle
  have hv : v ≫ jL = wL := hjL.factorHom_comp wL hle
  refine ⟨Additive.ofMul v, hv, ?_⟩
  apply Additive.toMul.injective
  apply hjL.hom_ext
  change (CommGroupScheme.groupHom fL ≫ v) ≫ jL = CommGroupScheme.groupHom sL ≫ jL
  rw [Category.assoc, hv, hsL]
  exact he

end Centralizer

section Roots

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {S T Z : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => baseMap k l
local notation "B" => GroupScheme.baseChange b
local notation "C" => CommGroupScheme.baseChange b
local notation "Gₗ" => baseChanged k l G
local notation "H" => weilRestriction k l Gₗ

private local instance : IsAffineHom (baseChanged k l G).X.hom := MorphismProperty.baseChange_obj
  (P := @IsAffineHom) b G.X inferInstance

private local instance : LocallyOfFiniteType (baseChanged k l G).X.hom := MorphismProperty.baseChange_obj
  (P := @LocallyOfFiniteType) b G.X inferInstance

private theorem restrict_ne_zero_of_torusCentralizer
    (i : S.toGrp ⟶ G) (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (j : Z.toGrp ⟶ G) (hj : (torusCentralizer i).IsRepresentedBy j)
    (w : T.toGrp ⟶ G) (v : T ⟶ Z) (hv : CommGroupScheme.groupHom v ≫ j = w)
    (f : S ⟶ T) (hf : CommGroupScheme.groupHom f ≫ w = i)
    (χ : characterLattice T) (hχ : χ ∈ roots w) : f ≫ χ ≠ 0 := by
  let : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  intro hzero
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ.2
  have hxi : x ∈ weightSpace i 0 := by
    have h := weightSpace_le_comp f w χ hx
    rwa [hf, hzero] at h
  have hxc := Lie.mem_torusCentralizer_of_mem_weightSpace_zero i x.toMul hxi
  rw [← hj.2] at hxc
  have hxzero := Lie.mem_weightSpace_zero_of_mem_torusCentralizer w x.toMul
    (range_le_torusCentralizer_of_factor w j (CommGroupScheme.groupHom v) hv _ hxc)
  exact hx0 ((Submodule.disjoint_def.mp (weightSpace_disjoint hT w hχ.1)) x hx hxzero)

/-- Every upper root restricts to a lower root, and all lower roots occur. -/
def WeilRootRestrictionStatement : Prop :=
  ∀ (i : S.toGrp ⟶ G), IsSplitTorus S.toGrp →
    ∀ (w : T.toGrp ⟶ H), IsSplitTorus T.toGrp →
      ∀ (f : S ⟶ T) (s : S ⟶ Z) (j : Z.toGrp ⟶ G),
        CommGroupScheme.groupHom s ≫ j = i →
        (torusCentralizer i).IsRepresentedBy j →
      ∀ (v : (C).obj T ⟶ (C).obj Z),
        CommGroupScheme.groupHom v ≫ (B).map j = (B).map w ≫ weilEvaluation k l Gₗ →
        (C).map f ≫ v = (C).map s →
        (fun χ => f ≫ χ) '' roots w = roots i

set_option maxHeartbeats 3500000 in
theorem weilRoots_image_restrict :
    WeilRootRestrictionStatement k l (G := G) (S := S) (T := T) (Z := Z) := by
  intro i hS w hT f s j hs hj v hv hf
  let wL : ((C).obj T).toGrp ⟶ Gₗ := (B).map w ≫ weilEvaluation k l Gₗ
  let fL := (C).map f
  let eT := characterLattice.baseChangeEquiv b T hT
  let eS := characterLattice.baseChangeEquiv b S hS
  have hw (χ : characterLattice T) : χ ∈ roots w ↔ eT χ ∈ roots wL :=
    AffineWeil.mem_roots_weil_iff k l Gₗ w hT χ
  have hi (χ : characterLattice S) : eS χ ∈ roots ((B).map i) ↔ χ ∈ roots i :=
    mem_roots_baseChange_iff (K := l) G S hS i χ
  have hsquare : CommGroupScheme.groupHom fL ≫ wL = (B).map i := by
    change CommGroupScheme.groupHom fL ≫ ((B).map w ≫ weilEvaluation k l Gₗ) = _
    rw [← hv, ← Category.assoc]
    change (CommGroupScheme.groupHom (fL ≫ v)) ≫ (B).map j = _
    rw [hf]
    change (B).map (CommGroupScheme.groupHom s) ≫ (B).map j = _
    rw [← Functor.map_comp, hs]
  have hjL : (torusCentralizer (T := (C).obj S) ((B).map i)).IsRepresentedBy ((B).map j) := by
    rw [torusCentralizer_baseChange]
    exact hj.baseChange b
  have hcomp (χ : characterLattice T) : fL ≫ eT χ = eS (f ≫ χ) :=
    (characterLattice.baseChange_precomp b f χ).symm
  have hR (α : characterLattice ((C).obj S)) :
      α ∈ roots ((B).map i) ↔ α ≠ 0 ∧ ∃ β ∈ roots wL, fL ≫ β = α := by
    rw [← hsquare]
    exact mem_roots_comp_iff (k := l) (G := Gₗ) (T := (C).obj T) (T' := (C).obj S)
      (hT.baseChange b) (hS.baseChange b) fL wL α
  ext α
  constructor
  · rintro ⟨χ, hχ, rfl⟩
    have hχL : eT χ ∈ roots wL := (hw χ).mp hχ
    have hχ0 : fL ≫ eT χ ≠ 0 :=
      restrict_ne_zero_of_torusCentralizer l (S := (C).obj S) (T := (C).obj T) (Z := (C).obj Z)
        ((B).map i) (hS.baseChange b) (hT.baseChange b) ((B).map j) hjL
        wL v hv fL hsquare (eT χ) hχL
    have hres : fL ≫ eT χ ∈ roots (T := (C).obj S) ((B).map i) :=
      (hR (fL ≫ eT χ)).mpr ⟨hχ0, eT χ, hχL, rfl⟩
    exact (hi (f ≫ χ)).mp (hcomp χ ▸ hres)
  · intro hα
    obtain ⟨_, β, hβ, hb⟩ := (hR (eS α)).mp ((hi α).mpr hα)
    obtain ⟨χ, rfl⟩ := eT.surjective β
    exact ⟨χ, (hw χ).mpr hβ, eS.injective ((hcomp χ).symm.trans hb)⟩

end Roots

end Langlands.Geometry.Building
