import Langlands.Geometry.Building.TameDescent.WeilRestrictionAdjunction
import Langlands.Geometry.Building.TameDescent.WeilRestrictionSplitTorus
import Langlands.Geometry.Building.SplitTorusNormalizerBaseChange
import Langlands.GroupScheme.Torus.FieldAutomorphismDescent

/-! # Normalizer and Weyl actions under Weil evaluation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "ev" => weilEvaluation k l G
local notation "θ" => weilRationalPointsEquiv k l G
local notation "Sₗ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S

private theorem weilEvaluation_comp_eq_iff (p q : S.toGrp ⟶ H) :
    (GroupScheme.baseChange b).map p ≫ ev = (GroupScheme.baseChange b).map q ≫ ev ↔ p = q := by
  constructor
  · intro h
    apply Grp.hom_ext
    apply (weilTestPointsEquiv k l G S.X).injective
    exact congrArg (fun f : (Sₗ).toGrp ⟶ G => f.hom.hom) h
  · rintro rfl
    rfl

/-- Weil evaluation transports the equation defining a normalizing automorphism
in both directions. -/
theorem isNormalizingPoint_weilEvaluatedTorus_iff (i : S.toGrp ⟶ H)
    (n : rationalPoints H) (σ : S ≅ S) :
    IsNormalizingPoint (weilEvaluatedTorus k l G i) (θ n)
      ((CommGroupScheme.baseChange b).mapIso σ) ↔ IsNormalizingPoint i n σ := by
  rw [IsNormalizingPoint, IsNormalizingPoint, ← weilEvaluation_comp_eq_iff k l G
    (i ≫ ((H).innerIso n).hom) (CommGroupScheme.groupHom σ.hom ≫ i)]
  simp only [weilEvaluatedTorus, Functor.map_comp, Category.assoc, weilEvaluation_innerIso]
  rfl

/-- The Weil equivalence carries the rational centralizer subgroup onto the
centralizer of the evaluated torus. -/
theorem mem_centralizerPoints_weilEvaluatedTorus_iff (i : S.toGrp ⟶ H)
    (z : rationalPoints H) :
    θ z ∈ centralizerPoints (weilEvaluatedTorus k l G i) ↔ z ∈ centralizerPoints i := by
  change IsNormalizingPoint (weilEvaluatedTorus k l G i) (θ z) (Iso.refl Sₗ) ↔
    IsNormalizingPoint i z (Iso.refl S)
  simpa only [Functor.mapIso_refl] using
    isNormalizingPoint_weilEvaluatedTorus_iff k l G i z (Iso.refl S)

/-- Descent of split-torus automorphisms identifies the rational normalizer
subgroups under the Weil equivalence. -/
theorem mem_normalizerPoints_weilEvaluatedTorus_iff (i : S.toGrp ⟶ H)
    (hS : IsSplitTorus S.toGrp) (n : rationalPoints H) :
    θ n ∈ normalizerPoints (weilEvaluatedTorus k l G i) ↔ n ∈ normalizerPoints i := by
  simp only [mem_normalizerPoints]
  constructor
  · rintro ⟨σ', hn⟩
    obtain ⟨σ, rfl⟩ := hS.automorphism_baseChange_surjective b σ'
    exact ⟨σ, (isNormalizingPoint_weilEvaluatedTorus_iff k l G i n σ).1 hn⟩
  · rintro ⟨σ, hn⟩
    exact ⟨_, (isNormalizingPoint_weilEvaluatedTorus_iff k l G i n σ).2 hn⟩

/-- The rational Weil equivalence restricted to the normalizers. -/
def weilNormalizerPointsEquiv (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp) :
    normalizerPoints i ≃* normalizerPoints (weilEvaluatedTorus k l G i) where
  toFun n := ⟨θ n.val, (mem_normalizerPoints_weilEvaluatedTorus_iff k l G i hS n.val).2 n.2⟩
  invFun n := ⟨(θ).symm n.val,
    (mem_normalizerPoints_weilEvaluatedTorus_iff k l G i hS ((θ).symm n.val)).1 (by
      rw [MulEquiv.apply_symm_apply]
      exact n.2)⟩
  left_inv n := Subtype.ext ((θ).symm_apply_apply n.val)
  right_inv n := Subtype.ext ((θ).apply_symm_apply n.val)
  map_mul' n m := Subtype.ext (map_mul (θ) n.val m.val)

@[simp]
theorem weilNormalizerPointsEquiv_val (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp)
    (n : normalizerPoints i) : (weilNormalizerPointsEquiv k l G i hS n).val = θ n.val := rfl

variable (i : S.toGrp ⟶ weilRestriction k l G) [Mono i.hom.hom.left]
  [Mono (weilEvaluatedTorus k l G i).hom.hom.left] (hS : IsSplitTorus S.toGrp)

omit [Mono i.hom.hom.left] in
theorem normalizingAut_weilNormalizerPointsEquiv (n : normalizerPoints i) :
    normalizingAut (weilEvaluatedTorus k l G i) (weilNormalizerPointsEquiv k l G i hS n) =
      (CommGroupScheme.baseChange b).mapIso (normalizingAut i n) :=
  (isNormalizingPoint_normalizingAut _ _).unique _
    ((isNormalizingPoint_weilEvaluatedTorus_iff k l G i n.val (normalizingAut i n)).2
      (isNormalizingPoint_normalizingAut i n))

/-- Character base change intertwines the Weyl actions of corresponding
normalizer points. -/
theorem weilCharacterBaseChange_weylAction (n : normalizerPoints i) (χ : characterLattice S) :
    characterLattice.baseChange b S (weylAction i n χ) =
      weylAction (weilEvaluatedTorus k l G i) (weilNormalizerPointsEquiv k l G i hS n)
        (characterLattice.baseChange b S χ) := by
  rw [weylAction_apply, weylAction_apply, normalizingAut_weilNormalizerPointsEquiv]
  exact characterLattice.baseChange_precomp b _ _

/-- Real cocharacter base change intertwines the derivatives of the normalizer
actions. -/
theorem weilCocharacterBaseChange_normalizerAction (n : normalizerPoints i) (v : V S) :
    splitCocharacterBaseChange (K := l) S hS (normalizerAction i n v) =
      normalizerAction (weilEvaluatedTorus k l G i) (weilNormalizerPointsEquiv k l G i hS n)
        (splitCocharacterBaseChange (K := l) S hS v) := by
  induction v using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [normalizerAction_tmul, splitCocharacterBaseChange_tmul,
      cocharacterLattice.baseChange_comp, normalizingAut_weilNormalizerPointsEquiv]
    rfl
  | add v w hv hw => simp only [map_add, hv, hw]

end Langlands.Geometry.Building
