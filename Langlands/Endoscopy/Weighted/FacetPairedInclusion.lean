import Langlands.Endoscopy.Weighted.FacetPairedWord
import Langlands.Endoscopy.Weighted.FacetSubsystemPlacement
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetOriginTorusTangent
import Langlands.Ngo.PrincipalRootBracketProof

/-! # Root homomorphisms in a restriction of charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Opposite
open Langlands.GroupScheme LocalSplitCell GeometricLie Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {j : M.G ⟶ C.G}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
attribute [local instance] Facet.affineBaseChange

local instance finiteExtension {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((BC).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

private local instance : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

/-- The opposite root in the chart's own index set. -/
def oppositeIndex (M : Chart S P) (a : S) : S :=
  M.L.index (M.p.toSplitPinning.rootDatum.reflectionPerm (M.L.index.symm a) (M.L.index.symm a))

theorem root_oppositeIndex (M : Chart S P) (a : S) :
    D.datum.root (M.oppositeIndex a) = -D.datum.root a := by
  apply M.L.weight.injective
  rw [oppositeIndex, M.L.root, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
    ← M.L.root, Equiv.apply_symm_apply, map_neg]

namespace Restricts

/-- Inclusion expressed in the pinned coordinates at both ends. -/
def pinMap (C : Chart R P) (M : Chart S P) (j : M.G ⟶ C.G) : (BC).obj M.G ⟶ (BC).obj C.G :=
  (((BC).obj M.G).innerIso (sectionOver K M.g)).hom ≫ (BC).map j ≫
    (((BC).obj C.G).innerIso (sectionOver K C.g)).inv

private theorem pinning_apply (C : Chart R P) (g : Lie.AffinePoints ((BC).obj C.G) K) :
    C.pinningToChart g = Lie.affineBaseChangeEquiv F K C.G K
      (g ≫ (((BC).obj C.G).innerIso (sectionOver K C.g)).hom.hom.hom) := by
  rw [comp_innerIso_hom, _root_.map_mul, _root_.map_mul, map_inv,
    affineBaseChangeEquiv_constantPoint_sectionOver]; rfl

theorem pinMap_point (C : Chart R P) (M : Chart S P) (j : M.G ⟶ C.G)
    (g : Lie.AffinePoints ((BC).obj M.G) K) :
    C.pinningToChart (g ≫ (pinMap C M j).hom.hom) = M.pinningToChart g ≫ j.hom.hom := by
  rw [pinning_apply, pinning_apply, ← Lie.affineBaseChangeEquiv_target,
    Category.assoc, ← Grp.comp_hom_hom, pinMap, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Grp.comp_hom_hom, Category.assoc]

variable (hj : C.Restricts M h j)

include hj in
theorem pinMap_raw (a : S) : Lie.targetMapLinear (pinMap C M j) K (M.raw a) =
    C.raw (Set.inclusion h a) := by
  apply (Placement.move C.g).injective
  have e (Y : Additive (lieKernel ((BC).obj M.G) K)) :
      Placement.move C.g (Lie.targetMapLinear (pinMap C M j) K Y) =
        Lie.targetMapLinear j K (Placement.move M.g Y) := by
    rw [Placement.move, Placement.move, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      Lie.targetEquiv_apply, Lie.targetEquiv_apply, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp,
      pinMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Lie.targetMapLinear_comp, LinearMap.comp_apply, Lie.kernelBaseChangeLinearEquiv_target]
  rw [e, Placement.move_apply, Placement.move_apply]
  exact hj.map_root a

private def pullTorus (C : Chart R P) (M : Chart S P) :
    C.p.toSplitPinning.torus ⟶ M.p.toSplitPinning.torus :=
  M.p.toSplitPinning.isSplitTorus.homOfCharacterMap
    (M.L.weight.symm.trans C.L.weight).toLinearMap.toAddMonoidHom

private theorem pullTorus_comp (C : Chart R P) (M : Chart S P) (χ : D.X) :
    pullTorus C M ≫ M.L.weight χ = C.L.weight χ := by
  rw [pullTorus, IsSplitTorus.homOfCharacterMap_comp]
  change C.L.weight (M.L.weight.symm (M.L.weight χ)) = _
  rw [LinearEquiv.symm_apply_apply]

include hj in
private theorem pinMap_square :
    CommGroupScheme.groupHom (pullTorus C M) ≫ M.p.toSplitPinning.inclusion ≫ pinMap C M j =
      C.p.toSplitPinning.inclusion := by
  let p := C.p.toSplitPinning
  have : Smooth p.torus.toGrp.X.hom := p.isSplitTorus.smooth
  have : IsReduced p.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_over_spec
      (CommRingCat.of K) _ p.torus.toGrp.X.hom
  have e (t : Lie.AffinePoints p.torus.toGrp K) :
      t ≫ (CommGroupScheme.groupHom (pullTorus C M) ≫ M.p.toSplitPinning.inclusion ≫
        pinMap C M j).hom.hom = t ≫ p.inclusion.hom.hom := by
    obtain ⟨b, hb, hv⟩ := hj.torus t
    have eb : t ≫ (CommGroupScheme.groupHom (pullTorus C M)).hom.hom = b := by
      apply EquivariantCharacterValueDescent.eq_of_characterValue_eq M.p.isSplitTorus
      intro ψ
      obtain ⟨χ, rfl⟩ := M.L.weight.surjective ψ
      rw [← Lie.characterValue_comp, pullTorus_comp, hv]
    apply C.pinningToChart.injective
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, eb, ← Category.assoc, pinMap_point]
    exact hb
  apply Grp.hom_ext
  refine hom_ext_of_denseRationalPoints
    (hasDenseRationalPoints_of_smooth_of_isSepClosed K p.torus.toGrp.X) fun z => ?_
  let a : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) K)) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
    Over.homMk (𝟙 _) (by simp [algSpec_obj_hom, Algebra.algebraMap_self]; rfl)
  apply Over.OverMorphism.ext
  simpa [a] using congrArg CommaMorphism.left (e (a ≫ z))

include hj in
theorem pinMap_equivariant {w : Ga K ⟶ (BC).obj M.G} {χ : D.X}
    (hw : VectorGroup.IsTorusEquivariant M.p.toSplitPinning.inclusion w (M.L.weight χ)) :
    VectorGroup.IsTorusEquivariant C.p.toSplitPinning.inclusion (w ≫ pinMap C M j) (C.L.weight χ) := by
  intro Z t c
  let b := t ≫ (CommGroupScheme.groupHom (pullTorus C M)).hom.hom
  have eb : (b ≫ M.p.toSplitPinning.inclusion.hom.hom) ≫ (pinMap C M j).hom.hom =
      t ≫ C.p.toSplitPinning.inclusion.hom.hom := by
    rw [← hj.pinMap_square, Grp.comp_hom_hom, Grp.comp_hom_hom]
    simp only [b, Category.assoc]
  have ev : VectorGroup.charValue (M.L.weight χ) Z b =
      VectorGroup.charValue (C.L.weight χ) Z t := by
    rw [← pullTorus_comp C M χ, VectorGroup.charValue, VectorGroup.charValue, comp_groupHom_comp]
  have e := congrArg (fun p => p ≫ (pinMap C M j).hom.hom) (hw Z b c)
  simp only [MonObj.mul_comp, GrpObj.inv_comp, ev, eb] at e
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  exact e

end Restricts

open Langlands.GroupScheme.Lie

/-- The differential of the coroot in the chart is the toral vector with
coordinates given by the coroot pairing. -/
private theorem move_coroot (M : Chart S P) (a : S) :
    Placement.move M.g (cocharacterLieVector
      (CommGroupScheme.groupHom (M.p.toSplitPinning.rootDatum.coroot (M.L.index.symm a)) ≫
        M.p.toSplitPinning.inclusion)) = M.expand (toralCoroot K a, 0) := by
  let p := M.p.toSplitPinning
  let ν := p.rootDatum.coroot (M.L.index.symm a)
  obtain ⟨ξ, hξ, e⟩ := M.toral (toralCoroot K a)
  have hc : IsToralTangent (cocharacterTangent ν) (M.L.coordinates (toralCoroot K a)) := by
    intro χ
    obtain ⟨ψ, rfl⟩ := M.L.weight.surjective χ
    rw [characterValue_cocharacterTangent_snd, LeviCoordinates.coordinates_apply,
      toralCoroot_apply, ← p.isRootDatum.1, M.L.pairing, Equiv.apply_symm_apply]
  have h : cocharacterLieVector (CommGroupScheme.groupHom ν ≫ p.inclusion) =
      toralVector p (cocharacterTangent ν) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (Category.assoc (gmInfinitesimal (k := K) 1).val
      (CommGroupScheme.groupHom ν).hom.hom p.inclusion.hom.hom).symm
  rw [Placement.move_apply, h, IsToralTangent.eq_of_isSplitTorus p.isSplitTorus hc hξ, e]

/-- The two root parameters are linked by their bracket. Once the first has
been normalized, the second has coefficient the inverse structure constant. -/
theorem opposite_tangent (M : Chart S P) (a : S) (h₂ : (2 : K) ≠ 0)
    {q : ℤ} (_hq : (q : K) ≠ 0)
    (hbr : ⁅M.root a, M.root (M.oppositeIndex a)⁆ = q • M.expand (toralCoroot K a, 0))
    {x y : Ga K ⟶ (BC).obj M.G} {v : Kˣ}
    (hy : VectorGroup.IsTorusEquivariant M.p.toSplitPinning.inclusion y
      (-M.p.toSplitPinning.rootDatum.root (M.L.index.symm a)))
    (hrel : ∀ Z, RootCell.RelationOver M.p.toSplitPinning.inclusion
      (M.p.toSplitPinning.rootDatum.coroot (M.L.index.symm a)) x y Z)
    (hx : v.val • targetMapLinear x K (gaEpsilon K) = M.raw a) :
    (v⁻¹).val • targetMapLinear y K (gaEpsilon K) = (q : K)⁻¹ • M.raw (M.oppositeIndex a) := by
  let b := M.oppositeIndex a
  let p := M.p.toSplitPinning
  let Y := (v⁻¹).val • targetMapLinear y K (gaEpsilon K)
  let V := weightSpace p.inclusion (M.L.weight (D.datum.root b))
  have dim : Module.finrank K V = 1 := by
    have e := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive
      p.isSplitTorus p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum (M.L.index.symm b)
    rw [← M.L.root, Equiv.apply_symm_apply] at e
    exact e
  have mem : Y ∈ V := by
    unfold Y
    apply V.smul_mem
    have he := LinkedRoots.tangent_mem hy
    rw [← M.L.root, Equiv.apply_symm_apply, ← map_neg, ← M.root_oppositeIndex] at he
    exact he
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨M.raw b, M.mem b⟩ : V)
    (fun e => M.nonzero b (congrArg Subtype.val e))).mp dim ⟨Y, mem⟩
  have es : s • M.raw b = Y := congrArg Subtype.val hs
  have e : ⁅M.raw a, Y⁆ = cocharacterLieVector
      (CommGroupScheme.groupHom (p.rootDatum.coroot (M.L.index.symm a)) ≫ p.inclusion) := by
    unfold Y
    rw [← hx, smul_lie, lie_smul, smul_smul, Units.mul_inv, one_smul]
    exact LinkedRoots.bracket_eq hrel
  have he := congrArg (Placement.move M.g) e
  rw [move_coroot, ← es, lie_smul, map_smul, Placement.move_apply,
    Lie.kernelBaseChangeLinearEquiv_lie, Lie.adjoint_lie] at he
  change s • ⁅M.root a, M.root b⁆ = M.expand (toralCoroot K a, 0) at he
  rw [hbr, ← Int.cast_smul_eq_zsmul K q, smul_smul] at he
  have hsq : s * (q : K) = 1 := smul_left_injective K (M.expand_toralCoroot_ne_zero h₂ a)
    (he.trans (one_smul K _).symm)
  exact es.symm.trans (congrArg (fun r : K => r • M.raw b) (eq_inv_of_mul_eq_one_left hsq))

end Langlands.Endoscopy.Weighted.Facet.Chart
