import Langlands.Geometry.Building.TameDescent.WeilRestrictionPoints
import Langlands.GroupScheme.Rational.AffineWeilSplitRankProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.SplitRankMaximality
import Langlands.GroupScheme.Quaternionic.OrthogonalMoritaWeightMultiplicity

/-! # Evaluation of maximal split tori of a Weil restriction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.SplitComponent

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "b" => baseMap k l
local notation "Rk" => CommRingCat.of k
local notation "Rl" => CommRingCat.of l

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- The composite of the scalar extension of an embedding with Weil evaluation. -/
abbrev weilEvaluatedTorus {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ weilRestriction k l G) :
    ((CommGroupScheme.baseChange b).obj S).toGrp ⟶ G :=
  (GroupScheme.baseChange b).map i ≫ weilEvaluation k l G

attribute [local instance] AffineWeil.coefficientBaseAlgebra AffineWeil.coefficientScalarTower

section Split

variable (I : Type u) [Finite I]

omit [FiniteDimensional k l] in
private theorem splitTorus_baseChange_affineCoordinates (C : CommAlgCat.{u} Rl)
    (p : (splitTorus (Spec Rk) I).affinePoints ((AffineWeil.restrictScalars k l).obj C)) :
    splitTorus.algebraPointsEquiv I C
        (affinePointsBaseChangeMulEquiv k l C (splitTorus (Spec Rk) I) p ≫
          (splitTorus.baseChangeIso b I).hom.hom.hom) =
      splitTorus.algebraPointsEquiv I ((AffineWeil.restrictScalars k l).obj C) p := by
  let U := (algSpec Rl).obj (op C)
  let V := (Over.map b).obj U
  let W := (algSpec Rk).obj (op ((AffineWeil.restrictScalars k l).obj C))
  let r : V ≅ W := ringTestRestrictScalarsIso k l C
  let T := splitTorus (Spec Rk) I
  let q := affinePointsBaseChangeMulEquiv k l C T p
  have hp : GroupScheme.baseChangePointsEquiv b T U q = r.hom ≫ p := by
    apply Over.OverMorphism.ext
    have h := congrArg (fun x => x.left)
      ((affinePointsBaseChangeMulEquiv k l C T).symm_apply_apply p)
    rw [GroupScheme.baseChangePointsEquiv_left, Over.comp_left]
    change _ = (𝟙 (Spec (CommRingCat.of C))) ≫ p.left
    rw [Category.id_comp]
    rwa [affinePointsBaseChangeMulEquiv_symm_left] at h
  have hc : splitTorus.unitsRestrict I r.hom (splitTorus.pointsEquiv I W p) =
      splitTorus.pointsEquiv I W p := by
    funext t
    apply Units.ext
    let x : Γ(Spec (CommRingCat.of C), ⊤) := ((splitTorus.pointsEquiv I W p) t).val
    change (𝟙 (Spec (CommRingCat.of C)) : _ ⟶ _).appTop x = x
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]
  have hcoords :
      splitTorus.pointsEquiv I U (q ≫ (splitTorus.baseChangeIso b I).hom.hom.hom) =
        splitTorus.pointsEquiv I W p :=
    (splitTorus.pointsEquiv_baseChangeIso_hom b I U q).trans
      ((congrArg (splitTorus.pointsEquiv I V) hp).trans
        ((splitTorus.pointsEquiv_naturality I r.hom p).trans hc))
  funext t
  apply Units.ext
  exact congrArg (fun v : I → (Γ(Spec (CommRingCat.of C), ⊤))ˣ =>
    (Scheme.ΓSpecIso (CommRingCat.of C)).hom (v t).val) hcoords

private theorem weilEvaluation_affinePoints_baseChange (C : CommAlgCat.{u} Rl)
    (x : (weilRestriction k l G).affinePoints ((AffineWeil.restrictScalars k l).obj C)) :
    affinePointsBaseChangeMulEquiv k l C (weilRestriction k l G) x ≫
        (weilEvaluation k l G).hom.hom =
      G.affinePointMap (AffineWeil.multiplication k C) (AffineWeil.pointsEquiv k l G C x) := by
  rw [AffineWeil.evaluation_affinePoints]
  change G.affinePointMap (AffineWeil.evaluationCoefficientMap k l C)
    (AffineWeil.pointsEquiv k l G C ((affinePointsBaseChangeMulEquiv k l C
      (weilRestriction k l G)).symm (affinePointsBaseChangeMulEquiv k l C
        (weilRestriction k l G) x))) = _
  rw [MulEquiv.symm_apply_apply]
  congr 1
  congr 1
  apply CommAlgCat.hom_ext
  ext c
  change (AffineWeil.evaluationCoefficientMap k l C).hom (1 ⊗ₜ[k] c) =
    (AffineWeil.multiplication k C).hom (1 ⊗ₜ[k] c)
  rw [AffineWeil.evaluationCoefficientMap_tmul, AffineWeil.multiplication_tmul]

set_option maxHeartbeats 600000 in
private theorem isClosedSubgroup_eval_splitTorus
    (i : splitTorus (Spec Rk) I ⟶ weilRestriction k l G)
    (hi : IsClosedSubgroup i) :
    IsClosedSubgroup ((GroupScheme.baseChange b).map i ≫ weilEvaluation k l G) := by
  let e := latticeCorep Rk (FreeAbelianGroup I)
  let eₗ := latticeCorep Rl (FreeAbelianGroup I)
  let d := AffineWeil.corepresentableBy k l G
  let α := natOfHom e d ((torusIso Rk I).hom ≫ i)
  let β := AffineWeil.counitTrans k G α
  let σ := torusIso Rl I ≪≫ (splitTorus.baseChangeIso b I).symm
  let j := σ.hom ≫ (GroupScheme.baseChange b).map i ≫ weilEvaluation k l G
  have hα : ∀ C, Function.Injective (α.app C) :=
    AffineWeil.Rank.natOfHom_injective e d _ (hi.iso_comp (torusIso Rk I))
  have hβ := AffineWeil.Rank.counit_classify_surjective k l G α hα
  have hc : IsClosedSubgroup (homOfNat G eₗ β) :=
    (isClosedSubgroup_groupSchemeMap eₗ (AffineCoordinates.corepresentation G) hβ).comp_iso
      (AffineCoordinates.groupSchemeIso G)
  have hj : j = homOfNat G eₗ β := by
    let : IsAffine (Corepresented.groupScheme _ eₗ).X.left := by
      change IsAffine (Spec (CommRingCat.of _))
      infer_instance
    apply AffinePointComparison.hom_ext
    intro C p
    let C₀ := (AffineWeil.restrictScalars k l).obj C
    let χ := Corepresented.affinePointsEquiv _ eₗ C p
    let χ₀ := (AffineWeil.latticeRestrict k l (FreeAbelianGroup I)).app C χ
    let p₀ := (Corepresented.affinePointsEquiv _ e C₀).symm χ₀
    let q₀ := p₀ ≫ (torusIso Rk I).hom.hom.hom
    let qₗ := affinePointsBaseChangeMulEquiv k l C (splitTorus (Spec Rk) I) q₀
    have hq : p ≫ (torusIso Rl I).hom.hom.hom =
        qₗ ≫ (splitTorus.baseChangeIso b I).hom.hom.hom := by
      apply (splitTorus.algebraPointsEquiv I C).injective
      rw [algebraPointsEquiv_torusIso, splitTorus_baseChange_affineCoordinates]
      change freeCharEquiv Rl I C χ = splitTorus.algebraPointsEquiv I C₀
        (p₀ ≫ (torusIso Rk I).hom.hom.hom)
      rw [algebraPointsEquiv_torusIso]
      change freeCharEquiv Rl I C χ =
        freeCharEquiv Rk I C₀ (Corepresented.affinePointsEquiv _ e C₀ p₀)
      rw [MulEquiv.apply_symm_apply]
      rfl
    have hσ : p ≫ σ.hom.hom.hom = qₗ := by
      change p ≫ (torusIso Rl I).hom.hom.hom ≫ (splitTorus.baseChangeIso b I).inv.hom.hom = _
      rw [← Category.assoc, hq, Category.assoc]
      have h := congrArg (fun f => f.hom.hom) (splitTorus.baseChangeIso b I).hom_inv_id
      rw [Grp.comp_hom_hom, Grp.id_hom_hom] at h
      rw [h, Category.comp_id]
    rw [homOfNat_affinePoints]
    change p ≫ σ.hom.hom.hom ≫ ((GroupScheme.baseChange b).map i).hom.hom ≫
      (weilEvaluation k l G).hom.hom = β.app C χ
    simp only [← Category.assoc]
    rw [hσ, ← affinePointsBaseChangeMulEquiv_comp, weilEvaluation_affinePoints_baseChange]
    rfl
  have hc' : IsClosedSubgroup j := hj.symm ▸ hc
  simpa only [j, ← Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
    using hc'.iso_comp σ.symm

end Split

/-- Evaluation maps a maximal split torus of the restriction to a maximal
split torus over the extension field. -/
theorem isMaximalSplitTorus_weilEvaluatedTorus [Algebra.IsSeparable k l]
    (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec Rk)} (i : S.toGrp ⟶ weilRestriction k l G)
    (hi : IsMaximalSplitTorus i) :
    IsMaximalSplitTorus (weilEvaluatedTorus k l G i) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hi.1.1
  let : Finite I := hI
  let eₗ := (GroupScheme.baseChange b).mapIso e ≪≫ splitTorus.baseChangeIso b I
  have hclosed : IsClosedSubgroup (weilEvaluatedTorus k l G i) := by
    have h := isClosedSubgroup_eval_splitTorus k l G I (e.inv ≫ i) (hi.1.2.iso_comp e.symm)
    rw [Functor.map_comp, Category.assoc] at h
    have h' := h.iso_comp ((GroupScheme.baseChange b).mapIso e)
    simpa only [Functor.mapIso_hom, ← Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, Functor.map_id,
      Category.id_comp] using h'
  refine IsSplitSubtorus.isMaximalSplitTorus_of_splitRank_le
    ⟨⟨I, hI, ⟨eₗ⟩⟩, hclosed⟩ I eₗ ?_
  have hH := isConnectedReductive_weilRestriction k l G hG
  rw [← affineWeilSplitRank k l G hG]
  exact le_of_eq ((maximalSplitTorusConjugacy k _ hH).2 S i hi I e).symm

/-- Extending a point of the torus and applying the evaluated embedding gives
its image under the rational Weil restriction equivalence. -/
theorem weilRationalPointsEquiv_map_torus {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ weilRestriction k l G) (t : rationalPoints S.toGrp) :
    weilRationalPointsEquiv k l G (rationalPoints.map i t) =
      rationalPoints.map (weilEvaluatedTorus k l G i) (rationalExtend k l S.toGrp t) := by
  rw [← weilEvaluation_rationalExtend, rationalExtend_map]
  simp only [weilEvaluatedTorus, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end Langlands.Geometry.Building
