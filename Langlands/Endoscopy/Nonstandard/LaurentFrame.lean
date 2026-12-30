import Langlands.Endoscopy.Nonstandard.LaurentSplit
import Langlands.Endoscopy.Nonstandard.LaurentTangent
import Langlands.Endoscopy.Nonstandard.PairedFrameProof

/-! # Identifying the characteristic in the Laurent frame -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.LaurentFrame

open Weighted Langlands.Ngo LaurentTangent
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Lie StarActionFiniteStage
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel _root_.CategoryTheory.MonObj

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra laurentSepAlgebra

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {σ : Γ →* D.datum.Aut}
  {k : Type} [Field k]

section
variable {S Y : Scheme} {f : S ⟶ Spec (CommRingCat.of k)} {b : Y ⟶ S}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {N : GroupScheme Y} {T : CommGroupScheme Y}

/-- Restate the square of inclusions in the inverse direction and with the
coefficient algebra as the base map for the split group. -/
private theorem inverse_square {c : Y ⟶ Spec (CommRingCat.of k)} (hc : b ≫ f = c)
    (p : SplitPinning H) (e : RootPairing.Equiv p.rootDatum D.datum)
    (i : T.toGrp ⟶ N) (w : D.X → characterLattice T)
    (φ : (GroupScheme.baseChange b).obj ((GroupScheme.baseChange f).obj H) ≅ N)
    (t : (CommGroupScheme.baseChange (b ≫ f)).obj p.torus ≅ T)
    (hi : (GroupScheme.baseChange (b ≫ f)).map p.inclusion ≫
      (groupTowerIsoOf f b (b ≫ f) rfl H ≪≫ φ).hom = CommGroupScheme.groupHom t.hom ≫ i)
    (hw : ∀ x, w x = t.inv ≫ characterLattice.baseChange (b ≫ f) p.torus (e.weightEquiv.symm x)) :
    ∃ t' : (CommGroupScheme.baseChange c).obj p.torus ≅ T,
      i ≫ (groupTowerIsoOf f b c hc H ≪≫ φ).inv =
        CommGroupScheme.groupHom t'.inv ≫ (GroupScheme.baseChange c).map p.inclusion ∧
      ∀ ξ, w (e.weightEquiv ξ) = t'.inv ≫ characterLattice.baseChange c p.torus ξ := by
  subst c
  refine ⟨t, ?_, fun ξ => ?_⟩
  · apply (cancel_mono (groupTowerIsoOf f b (b ≫ f) rfl H ≪≫ φ).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hi, ← Category.assoc]
    have ht : CommGroupScheme.groupHom t.inv ≫ CommGroupScheme.groupHom t.hom = 𝟙 _ :=
      congrArg CommGroupScheme.groupHom t.inv_hom_id
    rw [ht, Category.id_comp]
  · rw [hw, LinearEquiv.symm_apply_apply]
end


section Geometry
variable {R : Type} [Field R] [ValuativeRel R] [Algebra k ↥𝒪[R]] [Algebra k (SeparableClosure R)]
local notation "L" => SeparableClosure R
local notation "f₁" => Spec.algebraMap k 𝒪[R]
local notation "g₁" => Spec.algebraMap 𝒪[R] R
local notation "u₁" => algebraBaseMap R L
local notation "b₁" => (u₁ ≫ g₁)

private theorem frame_square (hc : b₁ ≫ f₁ = algebraBaseMap k L)
    {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[R])) Γ}
    {q : P.F.obj (op (Over.mk b₁))} {G : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom G.X.hom]
    {A : IntegralModel ↥𝒪[R] R G} {T : CommGroupScheme (Spec (CommRingCat.of R))} {i : T.toGrp ⟶ G}
    {w : D.X → characterLattice ((CommGroupScheme.baseChange u₁).obj T)}
    (fr : PinnedFrame k σ q A T i w) :
    ∃ t : (CommGroupScheme.baseChange (algebraBaseMap k L)).obj fr.pin.torus ≅
        (CommGroupScheme.baseChange u₁).obj T,
      (GroupScheme.baseChange u₁).map i ≫ (framedIso hc q A fr.B fr.model).inv =
        CommGroupScheme.groupHom t.inv ≫ (GroupScheme.baseChange (algebraBaseMap k L)).map fr.pin.inclusion ∧
      ∀ ξ, w (fr.e.weightEquiv ξ) = t.inv ≫ characterLattice.baseChange (algebraBaseMap k L) fr.pin.torus ξ := by
  let ψ := fr.B.chartIso q ≪≫ (GroupScheme.baseChange b₁).mapIso fr.model ≪≫
    groupTowerIsoOf g₁ u₁ b₁ rfl A.group ≪≫ (GroupScheme.baseChange u₁).mapIso A.genericIso
  have hi := fr.inclusion
  unfold pinnedGenericIso at hi
  exact inverse_square (T := (CommGroupScheme.baseChange u₁).obj T) hc fr.pin fr.e
    ((GroupScheme.baseChange u₁).map i) w ψ fr.t hi fr.weight
end Geometry

local notation "F" => LaurentSeries k
local notation "K" => SeparableClosure (LaurentSeries k)
local notation "f₀" => Spec.algebraMap k 𝒪[F]
local notation "g₀" => laurentPoint k
local notation "u₀" => algebraBaseMap F K
local notation "b₀" => (u₀ ≫ g₀)
local notation "T₀" => geometricTest g₀ K

variable (k) in
private theorem coeff : b₀ ≫ f₀ = algebraBaseMap k K := by
  change (Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ↥𝒪[F] F))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k ↥𝒪[F])) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

private theorem point (X : ToralPoint D K) :
    ((Over.mapPullbackAdj f₀).homEquiv T₀ (toralSpace k D.X)).symm (toralPointMorphism X) =
      testMap (coeff k) ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (toralPointAlgHom X)).op := by
  apply Over.OverMorphism.ext
  change (toralPointMorphism X).left ≫ pullback.fst _ _ = 𝟙 _ ≫ _
  rw [Category.id_comp]
  exact toralPointMorphism_fst X

/-- The image in the twisted base can be computed using the chosen frame,
even when the orbit is initially given only on the generic fibre. -/
theorem characteristic {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ}
    {q : P.F.obj (op T₀)} {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {A : IntegralModel ↥𝒪[F] F G} {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    {w : D.X → characterLattice ((CommGroupScheme.baseChange u₀).obj T)}
    (fr : PinnedFrame k σ q A T i w) (M : ToralTwist f₀ P σ)
    (V : RelativeVector fr.H) (W : RelativeVector ((GroupScheme.baseChange f₀).obj fr.H))
    (U : RelativeVector fr.B.bundle) (I : RelativeVector A.group) (Z : RelativeVector G)
    (d : U.X ≅ I.X) (hd : IsRelativeVectorIso fr.model U I d)
    {χ : vectorScheme fr.H ⟶ toralBase k fr.pin.rootDatum}
    {ε : toralBase k fr.pin.rootDatum ⟶ vectorScheme fr.H}
    (C : ToralTwist.KostantPair fr.pin fr.e M fr.B V W U χ ε)
    (x : Additive (lieKernel G F)) (g : Lie.AffinePoints G K)
    (z : lieKernel ((CommGroupScheme.baseChange u₀).obj T).toGrp K)
    (hg : adjoint G K g (GeometricLie.extend K G x).val =
      Additive.ofMul (targetMap i K (kernelBaseChangeEquiv F K T.toGrp K z)))
    (X : ToralPoint D K) (hw : ∀ a, X a = (characterValue (w a) z.val : DualNumber K).snd) :
    M.space.chart q (toralPointMorphism X) ≫ M.cover = geometricProjection g₀ K ≫
      genericPoint A I Z x ≫ d.inv ≫ C.pair.characteristic := by
  obtain ⟨t, hi, ht⟩ := frame_square (coeff k) fr
  obtain ⟨y, hy, hχ⟩ := LaurentSplit.exists_vector fr.pin fr.e t z (toralPointAlgHom X) i
    (framedIso (coeff k) q A fr.B fr.model) hi (GeometricLie.extend K G x).val g hg
    (fun ξ => by rw [toralPointAlgHom_linear, hw, ht]) χ C.isCharacteristic
  have he := genericPoint_frame (coeff k) q A fr.B fr.model V W U I Z d hd x y hy
  rw [← Category.assoc (geometricProjection g₀ K), ← he, Category.assoc, Iso.hom_inv_id_assoc,
    C.characteristic_frame, M.cover_chart]
  change M.base.chart q _ = M.base.chart q (
    (Over.mapPullbackAdj f₀).homEquiv T₀ _ (𝟙 _ ≫
      ((testMap (coeff k) ≫ vectorPoints fr.H K (kernelBaseChangeLinearEquiv k K fr.H K y)) ≫ χ) ≫
        (toralBaseIso k fr.e).inv))
  apply congrArg (M.base.chart q)
  rw [Category.id_comp, Category.assoc, Category.assoc, hχ]
  apply ((Over.mapPullbackAdj f₀).homEquiv T₀ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_right_symm, point, Category.assoc]

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.LaurentFrame
