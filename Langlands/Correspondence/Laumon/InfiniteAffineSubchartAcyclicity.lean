import Langlands.Correspondence.Laumon.InfiniteAffineSubchart
import Langlands.Correspondence.Laumon.InfiniteTorsionKernelChart
import Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction

/-!
# Local acyclicity of the torsion kernel on the strict affine subchart at infinity

Let `X₁ = 𝔸¹_{D'} ×_{D'} T_∞'` be the affine subchart of the chart at `∞'`, with structure map
`f₁ : X₁ ⟶ T_∞'`, and `G` the pullback to `X₁` of the torsion kernel
`infiniteFourierTorsionKernel k T ψ` on `𝔸¹_{D'}`. On the strict chart `X₁^nr`:

- the structure map `X₁^nr ⟶ S^nr` is locally acyclic relative to the pullback of `G` at every
  geometric point, given `InfiniteFourierTorsionAcyclicity k` and the transport of local
  acyclicity along open immersions of the source;
- the stalk of `G` at every geometric point of the special fibre of `X₁^nr` is zero.

The schemes `X₁`, `X₁^nr`, its special fibre and the generic fibre of its nearby cycles model are
affine.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The structure morphism `f₁ : X₁ ⟶ T_∞'` of the affine subchart. -/
abbrev infiniteAffineChartProjection : infiniteAffineChart k ⟶ Spec (.of (endRing k)) :=
  pullback.snd (infiniteAffineProjection k) (infiniteFourierTargetTrait k)

/-- The composite `S^nr ⟶ T_∞' ⟶ D'`. -/
abbrev infiniteAffineStrictBase : Spec (.of (endStrictRing k)) ⟶ (fourierDualCompletion k).left :=
  Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫ infiniteFourierTargetTrait k

instance infiniteAffineNearbyTotal_isAffine : IsAffine (traitNearbyModel (endStrictRingHom k)
    (infiniteAffineChartProjection k)).total :=
  inferInstanceAs (IsAffine (strictChart (endStrictRingHom k) (infiniteAffineChartProjection k)))

private theorem isAffine_pullback_of_affine {X Y S : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsAffine S] (p : X ⟶ S) (q : Y ⟶ S) :
    IsAffine (pullback p q) :=
  inferInstance

instance infiniteAffineNearbySpecial_isAffine :
    IsAffine (strictChartSpecial (endStrictRingHom k) (infiniteAffineChartProjection k)) := by
  have : IsAffine (strictChart (endStrictRingHom k) (infiniteAffineChartProjection k)) :=
    infiniteAffineNearbyTotal_isAffine k
  exact isAffine_pullback_of_affine
    (strictChartStructure (endStrictRingHom k) (infiniteAffineChartProjection k))
    (strictTraitSpecialPoint k)

instance : IsAffine (traitNearbyModel (endStrictRingHom k)
    (infiniteAffineChartProjection k)).generic := by
  have : IsAffine (strictChart (endStrictRingHom k) (infiniteAffineChartProjection k)) :=
    infiniteAffineNearbyTotal_isAffine k
  have : IsAffine (strictChartGeneric (endStrictRingHom k) (infiniteAffineChartProjection k)) :=
    isAffine_pullback_of_affine
      (strictChartStructure (endStrictRingHom k) (infiniteAffineChartProjection k))
      (strictTraitGenericPoint k)
  exact isAffine_pullback_of_affine
    (strictChartGenericPoint (endStrictRingHom k) (infiniteAffineChartProjection k))
    (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))

private theorem isLocallyAcyclicAtRelative_iteratedBaseChange
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    {X Y S S' : Scheme.{u}} (p : X ⟶ Y) (b : S ⟶ Y) (q : S' ⟶ S)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback (pullback.snd p b) q)
    (h : Etale.IsLocallyAcyclicAtRelative (pullback.snd p (q ≫ b))
      (y ≫ (pullbackLeftPullbackSndIso p b q).hom)
      ((Etale.upperStar AddCommGrpCat.{u + 1} (pullback.fst p (q ≫ b))).obj G)) :
    Etale.IsLocallyAcyclicAtRelative (pullback.snd (pullback.snd p b) q) y
      ((Etale.upperStar AddCommGrpCat.{u + 1} (pullback.fst (pullback.snd p b) q)).obj
        ((Etale.upperStar AddCommGrpCat.{u + 1} (pullback.fst p b)).obj G)) := by
  let e := pullbackLeftPullbackSndIso p b q
  have h' := (hS e.hom (pullback.snd p (q ≫ b)) y _).2 h
  rw [pullbackLeftPullbackSndIso_hom_snd] at h'
  exact isLocallyAcyclicAtRelative_of_iso hR _ y
    (((Etale.upperStarComp AddCommGrpCat.{u + 1} (pullback.fst (pullback.snd p b) q)
      (pullback.fst p b)).app G).symm ≪≫
      (Etale.upperStarComp AddCommGrpCat.{u + 1} e.hom (pullback.fst p (q ≫ b)) _
        (pullbackLeftPullbackSndIso_hom_fst p b q).symm).app G)
    h'

section Torsion

variable {k} [Fintype k] {T : Type (u + 1)} [CommRing T] [Invertible (Fintype.card k : T)]

/-- The pullback `G` to `X₁` of the torsion kernel on `𝔸¹_{D'}`. -/
abbrev infiniteAffineTorsionKernel (ψ : AddChar k T) :
    Sheaf (infiniteAffineChart k).smallEtaleTopology (ModuleCat.{u + 1} T) :=
  (Etale.upperStar (ModuleCat.{u + 1} T)
    (pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k))).obj
      (infiniteFourierTorsionKernel k T ψ)

/-- **Local acyclicity on the strict affine subchart.** Given `InfiniteFourierTorsionAcyclicity k`
and the transport of local acyclicity along open immersions of the source, the structure map
`X₁^nr ⟶ S^nr` is locally acyclic relative to the pullback of `G` at every geometric point. -/
theorem isLocallyAcyclicAtRelative_infiniteAffineChart
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    [Finite T] (hA : InfiniteFourierTorsionAcyclicity k) (ψ : AddChar k T)
    (hψ : ∃ c : k, IsUnit (ψ c - 1)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (y : Spec (.of Ω) ⟶ strictChart (endStrictRingHom k) (infiniteAffineChartProjection k)) :
    Etale.IsLocallyAcyclicAtRelative
      (strictChartStructure (endStrictRingHom k) (infiniteAffineChartProjection k)) y
      (forgetSheaf ((Etale.upperStar (ModuleCat.{u + 1} T)
        (strictChartProjection (endStrictRingHom k) (infiniteAffineChartProjection k))).obj
          (infiniteAffineTorsionKernel ψ))) := by
  let e := pullbackLeftPullbackSndIso (infiniteAffineProjection k) (infiniteFourierTargetTrait k)
    (Spec.map (CommRingCat.ofHom (endStrictRingHom k)))
  have h₁ : Etale.IsLocallyAcyclicAtRelative
      (pullback.snd (infiniteAffineProjection k) (infiniteAffineStrictBase k)) (y ≫ e.hom)
      ((Etale.upperStar AddCommGrpCat.{u + 1}
        (pullback.fst (infiniteAffineProjection k) (infiniteAffineStrictBase k))).obj
          (forgetSheaf (infiniteFourierTorsionKernel k T ψ))) :=
    hA T ψ hψ (Spec (.of (endStrictRing k))) (infiniteAffineStrictBase k) Ω (y ≫ e.hom)
  let p := strictChartProjection (endStrictRingHom k) (infiniteAffineChartProjection k)
  let j := pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k)
  let G := infiniteFourierTorsionKernel k T ψ
  let eG :
      forgetSheaf ((Etale.upperStar (ModuleCat.{u + 1} T) p).obj
        ((Etale.upperStar (ModuleCat.{u + 1} T) j).obj G)) ≅
      (Etale.upperStar AddCommGrpCat.{u + 1} p).obj
        ((Etale.upperStar AddCommGrpCat.{u + 1} j).obj (forgetSheaf G)) :=
    (upperStarForgetSheafIso p _).symm ≪≫
      (Etale.upperStar AddCommGrpCat.{u + 1} p).mapIso (upperStarForgetSheafIso j G).symm
  exact isLocallyAcyclicAtRelative_of_iso hR _ y eG
    (isLocallyAcyclicAtRelative_iteratedBaseChange hR hS (infiniteAffineProjection k)
      (infiniteFourierTargetTrait k) (Spec.map (CommRingCat.ofHom (endStrictRingHom k)))
      (forgetSheaf G) y h₁)

omit [Fintype k] in
/-- The geometric points of the special fibre of `X₁^nr` lie over `∞'`, outside `A × A'`. -/
theorem not_mem_range_fourierPlaneChartOpen {Ω : Type u} [Field Ω]
    (x : Spec (.of Ω) ⟶ strictChartSpecial (endStrictRingHom k) (infiniteAffineChartProjection k)) :
    ((strictChartPoint (endStrictRingHom k) (infiniteAffineChartProjection k) x ≫
        strictChartProjection (endStrictRingHom k) (infiniteAffineChartProjection k)) ≫
          pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k)).base
        (IsLocalRing.closedPoint Ω) ∉ Set.range (fourierPlaneChartOpen k).base := by
  rintro ⟨w, hw⟩
  have hr : (fourierPlaneChartOpen k) w ∈ (fourierPlaneChartOpen k).opensRange := ⟨w, rfl⟩
  rw [Scheme.Hom.opensRange_comp_of_isIso, AffineSpace.opensRange_map] at hr
  have hc := pullback_fst_comp_pullback_fst_comp_eq (infiniteAffineProjection k)
    (infiniteFourierTargetTrait k) (Spec.map (CommRingCat.ofHom (endStrictRingHom k)))
    (strictTraitSpecialPoint k)
  have h₁ : (x ≫ pullback.snd _ (strictTraitSpecialPoint k)).base (IsLocalRing.closedPoint Ω) ∈
      (strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫
        infiniteFourierTargetTrait k) ⁻¹ᵁ
          (ProjectiveLine.affineChart (Spec (.of k))).opensRange := by
    have e : ((x ≫ pullback.snd _ (strictTraitSpecialPoint k)) ≫
        strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫
          infiniteFourierTargetTrait k) =
        ((strictChartPoint (endStrictRingHom k) (infiniteAffineChartProjection k) x ≫
          strictChartProjection (endStrictRingHom k) (infiniteAffineChartProjection k)) ≫
            pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k)) ≫
              infiniteAffineProjection k := by
      simp only [Category.assoc] at hc ⊢
      rw [hc]
    show ((x ≫ pullback.snd _ (strictTraitSpecialPoint k)) ≫
        strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫
          infiniteFourierTargetTrait k).base (IsLocalRing.closedPoint Ω) ∈
        (ProjectiveLine.affineChart (Spec (.of k))).opensRange
    let p : 𝔸(PUnit.{u + 1}; ProjectiveLine (Spec (.of k))) ⟶ ProjectiveLine (Spec (.of k)) :=
      infiniteAffineProjection k
    let a := (strictChartPoint (endStrictRingHom k) (infiniteAffineChartProjection k) x ≫
        strictChartProjection (endStrictRingHom k) (infiniteAffineChartProjection k)) ≫
          pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k)
    have he := congrArg (fun (t : Spec (.of Ω) ⟶ ProjectiveLine (Spec (.of k))) ↦
      t (IsLocalRing.closedPoint Ω)) e
    exact he.symm ▸ (Scheme.Hom.comp_apply a p (IsLocalRing.closedPoint Ω)).symm ▸
      (congrArg (fun t ↦ p t) hw ▸ hr)
  rw [strictTraitSpecialPoint_preimage_affineChart] at h₁
  simp at h₁

/-- **The stalks of `G` vanish on the special fibre of `X₁^nr`.** -/
theorem isZero_sheafFiber_infiniteAffineTorsionKernel (ψ : AddChar k T) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ strictChartSpecial (endStrictRingHom k) (infiniteAffineChartProjection k)) :
    IsZero ((Scheme.pointSmallEtale (strictChartPoint (endStrictRingHom k)
      (infiniteAffineChartProjection k) x ≫
        strictChartProjection (endStrictRingHom k) (infiniteAffineChartProjection k))).sheafFiber.obj
          (infiniteAffineTorsionKernel ψ)) := by
  let L := (Etale.upperStar (ModuleCat.{u + 1} T) (fourierPairingPoint k)).obj
    (Etale.artinSchreierSheaf ψ)
  have e : infiniteFourierTorsionKernel k T ψ =
      (Etale.openImmersionLowerShriek (ModuleCat.{u + 1} T) (fourierPlaneChartOpen k)).obj L := rfl
  have h₀ := Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj (ModuleCat.{u + 1} T)
    (fourierPlaneChartOpen k) _ (not_mem_range_fourierPlaneChartOpen x) L
  have h₁ := h₀.of_iso
    (((Scheme.pointSmallEtale _).uliftSheafFiberIso (ModuleCat.{u + 1} T)).app _).symm
  rw [← e] at h₁
  exact h₁.of_iso ((Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} T)
    (pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k)) _).app _)

end Torsion

end Langlands.Henniart.Laumon
