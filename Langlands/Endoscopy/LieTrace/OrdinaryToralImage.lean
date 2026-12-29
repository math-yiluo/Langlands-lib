import Langlands.Endoscopy.LieTrace.OrdinaryToralChart
import Langlands.Endoscopy.LieTrace.OrdinaryDualStar
import Langlands.Endoscopy.LieTrace.OrdinaryDirectImage
import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Lie.GaloisFixedDescent

/-! # Descent of an ordinary toral image -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableToralClassProof
open Langlands.LinearAlgebra.RootDatumTranspose
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

section Descent

variable {U V : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Equivariance for the pullback on the actual characters over the splitting field. -/
def ChartEquivariant (b : (CBC).obj U ≅ (CBC).obj V) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (χ : characterLattice ((CBC).obj V)),
    characterLattice.galoisRepresentation F K U σ (b.hom ≫ χ) =
      b.hom ≫ characterLattice.galoisRepresentation F K V σ χ

/-- Descend the geometric isomorphism along a possibly infinite Galois extension. -/
theorem ChartEquivariant.descend [IsGalois F K] [IsAffineHom U.toGrp.X.hom]
    [IsAffineHom V.toGrp.X.hom] {b : (CBC).obj U ≅ (CBC).obj V} (h : ChartEquivariant b)
    (hV : IsSplitTorus ((CBC).obj V).toGrp) :
    ∃ a : U ≅ V, (CBC).map a.hom = b.hom := by
  let e : (BC).obj U.toGrp ≅ (BC).obj V.toGrp :=
    ⟨CommGroupScheme.groupHom b.hom, CommGroupScheme.groupHom b.inv,
      congrArg CommGroupScheme.groupHom b.hom_inv_id,
      congrArg CommGroupScheme.groupHom b.inv_hom_id⟩
  obtain ⟨f, hf⟩ := Descent.GaloisHom.exists_hom e.hom (by
    intro σ
    apply (cancel_epi (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) U.toGrp).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact congrArg CommGroupScheme.groupHom (galoisHomTransport_eq hV b.hom h σ))
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have : QuasiCompact (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.2
  have : IsIso ((BC).map f) := hf.symm ▸ e.isIso_hom
  have := isIso_of_baseChange (algebraBaseMap F K) f
  exact ⟨CommGroupScheme.isoOfGroupIso (asIso f), congrArg Additive.ofMul hf⟩

end Descent

variable {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.X.hom] [IsAffineHom H.X.hom] {y : Space H} {x : Space S}

/-- The image condition on rational tangent vectors can be tested after extension. -/
theorem RegularChart.point_of_geometricPoint (A : RegularChart y) (B : RegularChart x)
    (a : A.T ⟶ B.T) (ha : targetMap (CommGroupScheme.groupHom ((CBC).map a)) K
      (A.geometricPoint K) = B.geometricPoint K) :
    targetMap (CommGroupScheme.groupHom a) F A.t = B.t := by
  have : IsAffineHom A.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus A.maximal
  have : IsAffineHom B.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus B.maximal
  have : Smooth B.T.toGrp.X.hom := B.maximal.1.smooth
  have he := baseChange_targetMapLinear (K := K) (CommGroupScheme.groupHom a) (Additive.ofMul A.t)
  apply Additive.ofMul.injective
  apply lieKernelMapLinear_base_injective F K B.T.toGrp
  apply (kernelBaseChangeLinearEquiv F K B.T.toGrp K).symm.injective
  exact he.trans (congrArg Additive.ofMul ha)

omit [IsAffineHom H.X.hom] in
private theorem chart_split {p : GaloisPinningData F K S} {X : ToralPoint (pinningDatum p) K}
    (B : OrdinaryToralChart p X x) : IsSplitTorus ((CBC).obj B.R.T).toGrp := by
  let e : ((CBC).obj B.R.T).toGrp ≅ p.toSplitPinning.torus.toGrp :=
    ⟨CommGroupScheme.groupHom B.e.inv, CommGroupScheme.groupHom B.e.hom,
      congrArg CommGroupScheme.groupHom B.e.inv_hom_id,
      congrArg CommGroupScheme.groupHom B.e.hom_inv_id⟩
  exact IsSplitTorus.of_iso e p.toSplitPinning.isSplitTorus

namespace OrdinaryContext

variable [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {Y : ToralPoint (pinningDatum C.pinH) K}

local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum
local notation "T" => transpose PH PS C.ell
local notation "TH" => C.pinH.toSplitPinning.torus
local notation "TS" => C.pinS.toSplitPinning.torus

private theorem weyl_unique [CharZero F] (hr : ToralRegular (C.ambientCoordinates Y))
    (u v : (PS).weylGroup) (h : ∀ χ, C.ambientCoordinates Y (u.val.weightEquiv χ) =
      C.ambientCoordinates Y (v.val.weightEquiv χ)) : u.val.weightEquiv = v.val.weightEquiv := by
  apply mul_inv_eq_one.mp
  refine toralRegular_free (C.ambientCoordinates Y) hr
    (RegularToralStabilizerProof.weyl_unit C.pinS) (S := Set.univ) _
    (mul_mem (weightHom_mem_leviWeyl C.pinS u) (inv_mem (weightHom_mem_leviWeyl C.pinS v))) ?_
  intro χ
  exact (h (v.val.weightEquiv.symm χ)).trans
    (congrArg (C.ambientCoordinates Y) (v.val.weightEquiv.apply_symm_apply χ))

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

private theorem chart_action [CharZero F] (h : C.HasPinnedDualGroups)
    (hr : ToralRegular (C.ambientCoordinates Y)) (σ : K ≃ₐ[F] K)
    (u : (PH).weylGroup) (v : (PS).weylGroup)
    (hu : ∀ χ, Y (u.val.weightEquiv ((C.pinH.galoisAction σ).weightEquiv χ)) = σ (Y χ))
    (hv : ∀ χ, C.ambientCoordinates Y (v.val.weightEquiv ((C.pinS.galoisAction σ).weightEquiv χ)) =
      σ (C.ambientCoordinates Y χ)) (χ : characterLattice TS) :
    u.val.weightEquiv ((C.pinH.galoisAction σ).weightEquiv ((T) χ)) =
      (T) (v.val.weightEquiv ((C.pinS.galoisAction σ).weightEquiv χ)) := by
  obtain ⟨w, hw⟩ := h.exists_lift σ
  let w₀ : (PS).weylGroup := w
  change C.LiftsStar (w₀.val * (C.pinS.starAction σ).val) (C.pinH.starAction σ).val at hw
  rw [C.pinS.starAction_eq_galoisAction σ (C.split.1.1 σ),
    C.pinH.starAction_eq_galoisAction σ (C.split.2.1.1 σ)] at hw
  obtain ⟨u', hu'⟩ := exists_weyl_transpose h.carriesRoots u
  have ht (ψ : characterLattice TS) :
      u.val.weightEquiv ((C.pinH.galoisAction σ).weightEquiv ((T) ψ)) =
        (T) ((u' * w₀).val.weightEquiv ((C.pinS.galoisAction σ).weightEquiv ψ)) :=
    (congrArg u.val.weightEquiv (hw.weight ψ)).trans (hu' _)
  have he := weyl_unique hr (u' * w₀) v (by
    intro ξ
    obtain ⟨ψ, rfl⟩ := (C.pinS.galoisAction σ).weightEquiv.surjective ξ
    exact (congrArg Y (ht ψ).symm).trans ((hu ((T) ψ)).trans (hv ψ).symm))
  rw [ht, he]

variable (A : OrdinaryToralChart C.pinH Y y)
  (B : OrdinaryToralChart C.pinS (C.ambientCoordinates Y) x)
  (a : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus)
  (ha : ∀ t : cocharacterLattice C.pinH.toSplitPinning.torus, t ≫ a.hom = C.ell t)

include ha in
theorem chartEquivariant [CharZero F] [IsAlgClosed K] (h : C.HasPinnedDualGroups)
    (hr : ToralRegular (C.ambientCoordinates Y)) :
    ChartEquivariant (throughCharts A.e a B.e) := by
  intro σ χ
  obtain ⟨u, hA, hu⟩ := A.weyl_eval σ
  obtain ⟨v, hB, hv⟩ := B.weyl_eval σ
  obtain ⟨ψ, rfl⟩ : ∃ ψ : characterLattice TS, B.e.inv ≫ ψ = χ :=
    ⟨B.e.hom ≫ χ, B.e.inv_hom_id_assoc χ⟩
  rw [throughCharts_pullback, ← C.transpose_eq_pullback a ha, hA, hB, throughCharts_pullback,
    ← C.transpose_eq_pullback a ha, chart_action h hr σ u v hu hv]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
include ha in
theorem chart_geometricPoint :
    targetMap (CommGroupScheme.groupHom (throughCharts A.e a B.e).hom) K (A.R.geometricPoint K) =
      B.R.geometricPoint K := by
  apply coord_injective (chart_split B)
  intro χ
  obtain ⟨ψ, rfl⟩ : ∃ ψ : characterLattice TS, B.e.inv ≫ ψ = χ :=
    ⟨B.e.hom ≫ χ, B.e.inv_hom_id_assoc χ⟩
  change (characterValue ((throughCharts A.e a B.e).hom ≫ B.e.inv ≫ ψ)
    (A.R.geometricPoint K).val : DualNumber K).snd = _
  rw [throughCharts_pullback, ← C.transpose_eq_pullback a ha, A.coord]
  exact (B.coord ψ).symm

/-- Every point in the ambient toral class is reached by an admissible rational image. -/
theorem nonempty_imageAt_of_mem_toralTargets [CharZero F] [IsAlgClosure F K]
    (h : C.HasPinnedDualGroups) (hx : x ∈ C.toralTargets y) :
    Nonempty (C.ImageAt y x) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsGalois F K := IsSepClosure.isGalois
  obtain ⟨Z, hy, hr, hZ⟩ := hx
  obtain ⟨P⟩ := OrdinaryToralChart.nonempty (regular_of_ambient h.carriesRoots hr) hy
  obtain ⟨Q⟩ := OrdinaryToralChart.nonempty hr hZ
  obtain ⟨b, hb⟩ := DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv
    C.pinH.toSplitPinning.isSplitTorus C.pinS.toSplitPinning.isSplitTorus C.ell.toIntLinearEquiv
  have : IsAffineHom P.R.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus P.R.maximal
  have : IsAffineHom Q.R.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus Q.R.maximal
  obtain ⟨d, hd⟩ := (chartEquivariant P Q b hb h hr).descend (chart_split Q)
  refine ⟨⟨P.R, Q.R, d, ⟨Q.g, Q.e, P.g, P.e, Q.conj, P.conj, fun t => ?_⟩, ?_⟩⟩
  · rw [hd, throughCharts_comp, ← Category.assoc, hb]
    rfl
  · apply P.R.point_of_geometricPoint (K := K) Q.R
    rw [hd]
    exact chart_geometricPoint P Q b hb

end OrdinaryContext
end Langlands.Endoscopy.LieTrace
