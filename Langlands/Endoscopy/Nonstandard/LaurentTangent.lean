import Langlands.Endoscopy.Nonstandard.LaurentModel
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTowerProjection
import Langlands.Ngo.LieSectionCoordinatesProof
import Langlands.Ngo.TwistedCharacteristic

/-! # The differential of the geometric isomorphism in a pinned frame -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.LaurentTangent

open Weighted Langlands.Ngo TwistedGroup
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Lie StarActionFiniteStage
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel _root_.CategoryTheory.MonObj

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance affineExtension {R L : Type} [Field R] [Field L] [Algebra R L]
    {M : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap R L)).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd M.X.hom (algebraBaseMap R L)))

section
variable {S X Y : Scheme} {G H : GroupScheme S}

@[reassoc] private theorem map_fst (b : X ⟶ S) (i : G ⟶ H) :
    ((GroupScheme.baseChange b).map i).hom.hom.left ≫ pullback.fst H.X.hom b =
      pullback.fst G.X.hom b ≫ i.hom.hom.left :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem tower_fst (b : X ⟶ S) (j : Y ⟶ X) (a : Y ⟶ S)
    (ha : j ≫ b = a) (G : GroupScheme S) :
    (groupTowerIsoOf b j a ha G).hom.hom.hom.left ≫
      pullback.fst ((GroupScheme.baseChange b).obj G).X.hom j ≫ pullback.fst G.X.hom b =
    pullback.fst G.X.hom a := by
  rw [← groupTowerIsoOf_inv_projection b j a ha G, ← Category.assoc]
  have he := congrArg (fun z => z.hom.hom.left) (groupTowerIsoOf b j a ha G).hom_inv_id
  exact (congrArg (· ≫ pullback.fst G.X.hom a) he).trans (Category.id_comp _)

private theorem liePullback_points (f : X ⟶ S) (V : RelativeVector G)
    (W : RelativeVector ((GroupScheme.baseChange f).obj G)) (T : Over X)
    (x : (Over.map f).obj T ⟶ V.X) :
    (W.points T ((Over.mapPullbackAdj f).homEquiv T V.X x ≫ (liePullback f V W).inv)).val.left ≫
      pullback.fst G.X.hom f = (V.points _ x).val.left := by
  rw [← liePullback_spec f V W, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Equiv.symm_apply_apply]

/-- On a split thickening the action of the chart is the action of the frame
isomorphism, projected from the pulled-back group. -/
private theorem chart_fst {Γ : Type} [Group Γ] {P : EtaleRightTorsor S Γ} {a : Γ →* Aut G}
    (B : TwistedGroup P a) {T : Over S} (q : P.F.obj (op T))
    {U : Over T.left} (x : U ⟶ ((GroupScheme.baseChange T.hom).obj G).X) :
    (x ≫ (B.chartIso q).hom.hom.hom).left ≫ pullback.fst B.bundle.X.hom T.hom =
    (B.chart (TwistedSpace.frameOver P q U)
      (((Over.mapPullbackAdj T.hom).homEquiv U G.X).symm x)).left := by
  rw [B.chartIso_apply]
  let y := B.chart (TwistedSpace.frameOver P q U)
    (((Over.mapPullbackAdj T.hom).homEquiv U G.X).symm x)
  exact congrArg CommaMorphism.left
    (((Over.mapPullbackAdj T.hom).homEquiv U B.bundle.X).symm_apply_apply y)
end

open private Langlands.Ngo.section_restriction from Langlands.Ngo.LieSectionCoordinatesProof

variable {F : Type} [Field F] [ValuativeRel F] {k : Type} [Field k] [Algebra k ↥𝒪[F]]
  {Γ : Type} [Group Γ] {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

local notation "K" => SeparableClosure F
local notation "f₀" => Spec.algebraMap k 𝒪[F]
local notation "g₀" => Spec.algebraMap 𝒪[F] F
local notation "u₀" => algebraBaseMap F K
local notation "b₀" => (u₀ ≫ g₀)
local notation "T₀" => geometricTest g₀ K
local notation "DK" => ringTest K (DualNumber K)

/-- The generic point of the integral Lie scheme determined by a rational tangent. -/
def genericPoint (A : IntegralModel ↥𝒪[F] F G) (I : RelativeVector A.group)
    (Z : RelativeVector G) (x : Additive (lieKernel G F)) : Over.mk g₀ ⟶ I.X :=
  Over.homMk ((lieSectionEquiv Z x).left ≫ (A.lieGenericIso I Z).inv.left ≫
    pullback.fst _ _) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      have h := (lieSectionEquiv Z x ≫ (A.lieGenericIso I Z).inv).w
      change (_ ≫ _) ≫ pullback.snd _ _ = 𝟙 _ at h
      rw [h]
      exact Category.id_comp g₀)

private theorem genericPoint_value (A : IntegralModel ↥𝒪[F] F G) (I : RelativeVector A.group)
    (Z : RelativeVector G) (x : Additive (lieKernel G F)) :
    affineThickeningMap K ≫ (I.points T₀ (geometricProjection g₀ K ≫ genericPoint A I Z x)).val.left =
      (GeometricLie.extend K G x).val.toMul.val.left ≫ A.genericIso.inv.hom.hom.left ≫
        pullback.fst A.group.X.hom g₀ := by
  let U := (relativeVectorBaseChange.2.1 g₀ I).1.some
  let d := (relativeVectorBaseChange.1 A.genericIso U Z).choose
  have hd : IsRelativeVectorIso A.genericIso U Z d :=
    (relativeVectorBaseChange.1 A.genericIso U Z).choose_spec.1
  let t : ringTest F K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) := Over.homMk u₀ (by simp; rfl)
  let z := t ≫ lieSectionEquiv Z x
  have hu : (U.points _ (z ≫ d.inv)).val = (Z.points _ z).val ≫ A.genericIso.inv.hom.hom := by
    have he := hd _ (z ≫ d.inv)
    rw [Category.assoc, d.inv_hom_id, Category.comp_id] at he
    rw [he, Category.assoc]
    have hi := congrArg (fun a => a.hom.hom) A.genericIso.hom_inv_id
    exact (Category.comp_id _).symm.trans (congrArg ((U.points _ (z ≫ d.inv)).val ≫ ·) hi.symm)
  have hp : geometricProjection g₀ K ≫ genericPoint A I Z x =
      ((Over.mapPullbackAdj g₀).homEquiv (ringTest F K) I.X).symm
        ((z ≫ d.inv) ≫ (liePullback g₀ I U).hom) := by
    apply Over.OverMorphism.ext
    change u₀ ≫ (lieSectionEquiv Z x).left ≫ (d.inv.left ≫ (liePullback g₀ I U).hom.left) ≫ _ =
      (((u₀ ≫ (lieSectionEquiv Z x).left) ≫ d.inv.left) ≫ (liePullback g₀ I U).hom.left) ≫ _
    simp only [Category.assoc]
    rfl
  rw [hp]
  refine (congrArg (affineThickeningMap K ≫ ·)
    (liePullback_spec g₀ I U (ringTest F K) (z ≫ d.inv))).trans ?_
  rw [hu, Over.comp_left, ← Category.assoc, ← Category.assoc]
  exact (congrArg (fun v => (v ≫ A.genericIso.inv.hom.hom.left) ≫ pullback.fst A.group.X.hom g₀)
    (Langlands.Ngo.section_restriction Z K x)).trans (Category.assoc _ _ _)

section Split
variable {S : Scheme} {L : Type} [Field L] [Algebra k L]
  {f : S ⟶ Spec (CommRingCat.of k)} {b : Spec (CommRingCat.of L) ⟶ S}

/-- Identify the two presentations of the same geometric test. -/
def testMap (hk : b ≫ f = algebraBaseMap k L) : (Over.map f).obj (Over.mk b) ⟶ ringTest k L :=
  Over.homMk (𝟙 _) ((Category.id_comp _).trans hk.symm)

private theorem split_value (hk : b ≫ f = algebraBaseMap k L)
    (V : RelativeVector H) (W : RelativeVector ((GroupScheme.baseChange f).obj H))
    (y : Additive (lieKernel H L)) :
    affineThickeningMap L ≫ (W.points (Over.mk b)
      (((Over.mapPullbackAdj f).homEquiv _ (vectorScheme H) (testMap hk ≫ vectorPoints H L y)) ≫
        (splitLieChart V f W).inv)).val.left ≫ pullback.fst H.X.hom f = y.toMul.val.left := by
  let z := testMap hk ≫ vectorPoints H L y
  change affineThickeningMap L ≫ (W.points _
    (((Over.mapPullbackAdj f).homEquiv _ _ z) ≫ (Over.pullback f).map (affineLieChart V).hom ≫
      (liePullback f V W).inv)).val.left ≫ _ = _
  rw [← Category.assoc ((Over.mapPullbackAdj f).homEquiv _ _ z),
    ← Adjunction.homEquiv_naturality_right, liePullback_points]
  dsimp only [z]
  rw [Category.assoc, V.naturality, Over.comp_left]
  change affineThickeningMap L ≫ prod.map (𝟙 (Spec (CommRingCat.of L))) (𝟙 dualSpec) ≫
    (V.points _ (vectorPoints H L y ≫ (affineLieChart V).hom)).val.left = _
  rw [prod.map_id_id, Category.id_comp]
  exact affineLieChart_spec V L y

local notation "DL" => ringTest L (DualNumber L)

/-- Change from the affine to the product presentation of the thickening. -/
private def thickeningOver (b : Spec (CommRingCat.of L) ⟶ S) :
    (Over.map b).obj DL ⟶ infinitesimal (Over.mk b) :=
  Over.homMk (affineThickeningMap L) (by
    change affineThickeningMap L ≫ prod.fst ≫ b = (DL).hom ≫ b
    rw [← Category.assoc, affineThickeningMap, prod.lift_fst]
    rfl)

private theorem thickening_proj (b : Spec (CommRingCat.of L) ⟶ S) :
    thickeningOver b ≫ infinitesimalProj (Over.mk b) = Over.homMk (DL).hom rfl := by
  apply Over.OverMorphism.ext
  exact prod.lift_fst _ _

variable {ρ : EtaleRightTorsor S Γ} {τ : Γ →* Aut H}
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut H).comp τ))
  (V : RelativeVector H) (W : RelativeVector ((GroupScheme.baseChange f).obj H))
  (U : RelativeVector B.bundle) (q : ρ.F.obj (op (Over.mk b)))

private theorem frame_value (hk : b ≫ f = algebraBaseMap k L)
    (y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k L)).obj H) L)) :
    affineThickeningMap L ≫ (U.points _ (B.splitLieFrame V W U q
      (testMap hk ≫ vectorPoints H L (kernelBaseChangeLinearEquiv k L H L y)))).val.left =
    y.toMul.val.left ≫ (groupTowerIsoOf f b _ hk H).hom.hom.hom.left ≫
      (B.chartIso q).hom.hom.hom.left ≫ pullback.fst B.bundle.X.hom b := by
  let z := testMap hk ≫ vectorPoints H L (kernelBaseChangeLinearEquiv k L H L y)
  let w := (Over.mapPullbackAdj f).homEquiv (Over.mk b) _ z ≫ (splitLieChart V f W).inv
  let j := y.toMul.val ≫ (groupTowerIsoOf f b _ hk H).hom.hom.hom
  have hj : thickeningOver b ≫ (W.points _ w).val =
      ((Over.mapPullbackAdj b).homEquiv DL ((GroupScheme.baseChange f).obj H).X).symm j := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (affineThickeningMap L ≫ (W.points _ w).val.left) ≫ pullback.fst H.X.hom f =
        ((y.toMul.val.left ≫ (groupTowerIsoOf f b _ hk H).hom.hom.hom.left) ≫
          pullback.fst _ b) ≫ pullback.fst H.X.hom f
      rw [Category.assoc, Category.assoc, Category.assoc, tower_fst]
      exact (split_value hk V W (kernelBaseChangeLinearEquiv k L H L y)).trans
        (affineBaseChangeEquiv_left k L H (DualNumber L) y.toMul.val)
    · exact (Over.w (thickeningOver b ≫ (W.points _ w).val)).trans
        (Over.w (((Over.mapPullbackAdj b).homEquiv DL ((GroupScheme.baseChange f).obj H).X).symm j)).symm
  change affineThickeningMap L ≫ (U.points _ (B.lieChart W U q (𝟙 _ ≫ w))).val.left = _
  rw [Category.id_comp, B.lieChart_spec]
  have he := B.naturality (thickeningOver b) (ρ.F.map (infinitesimalProj (Over.mk b)).op q)
    (W.points _ w).val
  rw [← Functor.map_comp_apply, ← op_comp, thickening_proj, hj] at he
  refine (congrArg CommaMorphism.left he.symm).trans ?_
  refine (chart_fst B q j).symm.trans ?_
  simp only [j, Over.comp_left, Category.assoc]
  rfl

end Split

section Geometry
variable [Algebra k (SeparableClosure F)]
variable (hk : (algebraBaseMap F (SeparableClosure F) ≫ Spec.algebraMap 𝒪[F] F) ≫
    Spec.algebraMap k 𝒪[F] = algebraBaseMap k (SeparableClosure F))
  {τ : Γ →* Aut H} (q : P.F.obj (op (geometricTest (Spec.algebraMap 𝒪[F] F)
    (SeparableClosure F)))) (A : IntegralModel ↥𝒪[F] F G)
  (B : TwistedGroup P (((GroupScheme.baseChange (Spec.algebraMap k 𝒪[F])).mapAut H).comp τ))
  (m : B.bundle ≅ A.group)

/-- The geometric isomorphism written with the given coefficient algebra. -/
def framedIso : (GroupScheme.baseChange (algebraBaseMap k K)).obj H ≅
    (GroupScheme.baseChange u₀).obj G :=
  groupTowerIsoOf f₀ b₀ _ hk H ≪≫ B.chartIso q ≪≫
    (GroupScheme.baseChange b₀).mapIso m ≪≫ groupTowerIsoOf g₀ u₀ b₀ rfl A.group ≪≫
    (GroupScheme.baseChange u₀).mapIso A.genericIso

private theorem iso_cancel {S Y : Scheme} {M N : GroupScheme S} (i : M ≅ N)
    (r : M.X.left ⟶ Y) :
    i.hom.hom.hom.left ≫ i.inv.hom.hom.left ≫ r = r := by
  rw [← Category.assoc]
  exact (congrArg (fun z => z.hom.hom.left ≫ r) i.hom_inv_id).trans (Category.id_comp _)

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem framedIso_projection :
    (framedIso hk q A B m).hom.hom.hom.left ≫ pullback.fst G.X.hom u₀ ≫
      A.genericIso.inv.hom.hom.left ≫ pullback.fst A.group.X.hom g₀ =
    (groupTowerIsoOf f₀ b₀ _ hk H).hom.hom.hom.left ≫ (B.chartIso q).hom.hom.hom.left ≫
      pullback.fst B.bundle.X.hom b₀ ≫ m.hom.hom.hom.left := by
  change ((groupTowerIsoOf f₀ b₀ _ hk H).hom.hom.hom.left ≫ (B.chartIso q).hom.hom.hom.left ≫
    ((GroupScheme.baseChange b₀).map m.hom).hom.hom.left ≫
    (groupTowerIsoOf g₀ u₀ b₀ rfl A.group).hom.hom.hom.left ≫
    ((GroupScheme.baseChange u₀).map A.genericIso.hom).hom.hom.left) ≫ _ ≫ _ ≫ _ = _
  simp only [Category.assoc, map_fst_assoc, iso_cancel, tower_fst, map_fst]

/-- Comparing dual-number points identifies the framed split vector with the
base change of the rational tangent in the integral model. -/
theorem genericPoint_frame (V : RelativeVector H)
    (W : RelativeVector ((GroupScheme.baseChange f₀).obj H)) (U : RelativeVector B.bundle)
    (I : RelativeVector A.group) (Z : RelativeVector G) (d : U.X ≅ I.X)
    (hd : IsRelativeVectorIso m U I d) (x : Additive (lieKernel G F))
    (y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj H) K))
    (hy : kernelBaseChangeLinearEquiv F K G K (targetMapLinear (framedIso hk q A B m).hom K y) =
      (GeometricLie.extend K G x).val) :
    B.splitLieFrame V W U q (testMap hk ≫ vectorPoints H K (kernelBaseChangeLinearEquiv k K H K y)) ≫
      d.hom = geometricProjection g₀ K ≫ genericPoint A I Z x := by
  apply (I.points _).injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  let := relativeVectorAffine.1 K
  apply (cancel_epi (affineThickeningMap K)).mp
  rw [genericPoint_value, hd, Over.comp_left, ← Category.assoc, frame_value, ← hy]
  have he := affineBaseChangeEquiv_left F K G (DualNumber K)
    (targetMapLinear (framedIso hk q A B m).hom K y).toMul.val
  refine Eq.trans ?_ (congrArg (· ≫ A.genericIso.inv.hom.hom.left ≫ pullback.fst A.group.X.hom g₀)
    he.symm)
  change _ = ((y.toMul.val.left ≫ (framedIso hk q A B m).hom.hom.hom.left) ≫
    pullback.fst G.X.hom u₀) ≫ _ ≫ _
  simp only [Category.assoc, framedIso_projection]

end Geometry
end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.LaurentTangent
