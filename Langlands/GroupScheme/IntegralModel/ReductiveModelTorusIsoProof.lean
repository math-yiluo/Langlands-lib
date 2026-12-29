import Langlands.GroupScheme.Reductive.TorusAdaptedCoverDescent
import Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoStatement
import Langlands.GroupScheme.IntegralModel.HyperspecialSplitTorusFibres
import Langlands.GroupScheme.IntegralModel.TorusModelGenericSplitting
import Langlands.GroupScheme.IntegralModel.ValuedCoefficientDescent
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.IntegralModel.LocalReductivity
import Langlands.GroupScheme.Reductive.AffinePinnedIsomorphismTheoremProof
import Langlands.GroupScheme.Reductive.GeometricRootDatumComparison
import Langlands.GroupScheme.Reductive.FibrewiseRootDatumComparison
import Langlands.GroupScheme.Reductive.AffineSplitSurjectionFieldIsogeny
import Langlands.GroupScheme.Reductive.LocalSplitRootSpaces
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.SplitExistence.IntegralBase
import Langlands.GroupScheme.Torus.RelativeDescent
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.FibrewiseMaximalTransport
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Proof: isomorphisms of reductive integral models adapted to integral maximal tori -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.GroupScheme

/-- Two homomorphisms of coordinate split tori agree once they agree after composition with
every exponent character of the target. -/
theorem splitTorus.hom_ext_exponentCharacter {S : Scheme.{u}} {I I' : Type u} [Fintype I]
    [Fintype I'] {σ₁ σ₂ : splitTorus.commGroupScheme S I ⟶ splitTorus.commGroupScheme S I'}
    (h : ∀ m : I' → ℤ, σ₁ ≫ splitTorus.exponentCharacter S I' m =
      σ₂ ≫ splitTorus.exponentCharacter S I' m) :
    σ₁ = σ₂ := by
  classical
  apply CommGroupScheme.hom_ext_points
  intro U x
  apply (splitTorus.pointsEquiv I' U).injective
  funext j'
  have hj := congrArg
    (fun χ => Gm.pointsEquiv S U (x ≫ (CommGroupScheme.groupHom χ).hom.hom)) (h (Pi.single j' 1))
  simp only at hj
  rw [comp_groupHom_comp, comp_groupHom_comp, splitTorus.pointsEquiv_exponentCharacter,
    splitTorus.pointsEquiv_exponentCharacter] at hj
  have key : ∀ g : I' → (Γ(U.left, ⊤))ˣ, ∏ l, g l ^ (Pi.single j' (1 : ℤ) : I' → ℤ) l = g j' := by
    intro g
    rw [Finset.prod_eq_single j' (fun l _ hl => by rw [Pi.single_eq_of_ne hl 1, zpow_zero])
      (fun h => absurd (Finset.mem_univ j') h)]
    simp
  rw [key, key] at hj
  exact hj

end Langlands.GroupScheme

namespace Langlands.GroupScheme.IntegralModel

open Langlands.LocalGalois.Separable

/-- **Isomorphisms of reductive integral models adapted to integral maximal tori.** -/
theorem reductiveModelTorusIso : ReductiveModelTorusIsoStatement.{u} := by
  intro F _ _ _ _ G H hG hH M N hMs hNs hMred hNred T S i j hT hS hi hj hiT hjS τ f hf
  -- the maximal unramified integers
  let A := fixedFieldIntegers F
  let L := inertiaFixedField F
  let : Algebra ↥𝒪[F] A :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] A L :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsDiscreteValuationRing A :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let : HenselianLocalRing A := fixedFieldIntegersIsHenselian F
  let := (residueToFixedField F).toAlgebra
  let : IsAlgClosure 𝓀[F] (IsLocalRing.ResidueField A) := fixedFieldResidueIsAlgClosure F
  let : IsAlgClosed (IsLocalRing.ResidueField A) := IsAlgClosure.isAlgClosed 𝓀[F]
  have hloc : IsLocalHom (algebraMap ↥𝒪[F] A) :=
    Valuation.HasExtension.instIsLocalHomValuationInteger
      (vR := ValuativeRel.valuation F) (vS := fixedFieldValuation F)
  -- reductivity of the models
  have hMr : IsReductive M.group := M.isReductive_of_reductive_localField hG hMred
  have hNr : IsReductive N.group := N.isReductive_of_reductive_localField hH hNred
  let p : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ↥𝒪[F]) := Spec.algebraMap ↥𝒪[F] A
  let MA := M.baseChange A L
  let NA := N.baseChange A L
  have hMAr : IsReductive MA.group := hMr.baseChange p
  have hNAr : IsReductive NA.group := hNr.baseChange p
  let : Smooth MA.group.X.hom := hMAr.smooth
  let : Smooth NA.group.X.hom := hNAr.smooth
  let : IsAffineHom MA.group.X.hom := hMAr.isAffineHom
  let : IsAffineHom NA.group.X.hom := hNAr.isAffineHom
  -- the split tori over `A`
  let dT := RelativeTorus.henselianSplitting (R := A) (k := IsLocalRing.ResidueField A)
    IsLocalRing.residue_surjective (T := ((CommGroupScheme.baseChange p).obj T).toGrp)
    (hT.baseChange p)
  let dS := RelativeTorus.henselianSplitting (R := A) (k := IsLocalRing.ResidueField A)
    IsLocalRing.residue_surjective (T := ((CommGroupScheme.baseChange p).obj S).toGrp)
    (hS.baseChange p)
  let I := dT.index
  let I' := dS.index
  let : Fintype I := Fintype.ofFinite I
  let : Fintype I' := Fintype.ofFinite I'
  let eT : ((CommGroupScheme.baseChange p).obj T).toGrp ≅ splitTorus (Spec (CommRingCat.of A)) I :=
    dT.iso
  let eS : ((CommGroupScheme.baseChange p).obj S).toGrp ≅
      splitTorus (Spec (CommRingCat.of A)) I' :=
    dS.iso
  let i' : splitTorus (Spec (CommRingCat.of A)) I ⟶ MA.group :=
    eT.inv ≫ (GroupScheme.baseChange p).map i
  let j' : splitTorus (Spec (CommRingCat.of A)) I' ⟶ NA.group :=
    eS.inv ≫ (GroupScheme.baseChange p).map j
  have hic : IsClosedSubgroup i' := IsClosedSubgroup.iso_comp eT.symm (hi.baseChange _)
  have hjc : IsClosedSubgroup j' := IsClosedSubgroup.iso_comp eS.symm (hj.baseChange _)
  have himax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) i' :=
    isFibrewiseMaximalTorus_baseChange_of_residue hMr i hi hiT eT
  have hjmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I') j' :=
    isFibrewiseMaximalTorus_baseChange_of_residue hNr j hj hjS eS
  -- the root data over `A`
  obtain ⟨J, P, hP, hlinesP⟩ := localSplitDataOfFibrewiseMaximalTorus A MA.group hMAr I i' hic himax
  obtain ⟨J', Q, hQ, hlinesQ⟩ := localSplitDataOfFibrewiseMaximalTorus A NA.group hNAr I' j' hjc
    hjmax
  have : Finite J := hP.finite
  have : Finite J' := hQ.finite
  have : P.IsReduced := hP.isReduced
  have : Q.IsReduced := hQ.isReduced
  -- the generic fibres over `L`
  let : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  let : Smooth T.toGrp.X.hom := hT.smooth
  let : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  let : Smooth S.toGrp.X.hom := hS.smooth
  let eT' := genericTorusIso (K := F) T A L eT
  let eS' := genericTorusIso (K := F) S A L eS
  have hgT : MA.genericSplitTorusHom i' = CommGroupScheme.groupHom eT'.hom ≫
      (GroupScheme.baseChange (Spec.algebraMap F L)).map (M.genericTorusMap T i) :=
    genericSplitTorusHom_baseChange M T A L eT i
  have hgS : NA.genericSplitTorusHom j' = CommGroupScheme.groupHom eS'.hom ≫
      (GroupScheme.baseChange (Spec.algebraMap F L)).map (N.genericTorusMap S j) :=
    genericSplitTorusHom_baseChange N S A L eS j
  let τL := (CommGroupScheme.baseChange (Spec.algebraMap F L)).mapIso τ
  let σ : splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I ≅
      splitTorus.commGroupScheme (Spec (CommRingCat.of L)) I' := eT' ≪≫ τL ≪≫ eS'.symm
  let fL := (GroupScheme.baseChange (Spec.algebraMap F L)).mapIso f
  have hsq : MA.genericSplitTorusHom i' ≫ fL.hom =
      CommGroupScheme.groupHom σ.hom ≫ NA.genericSplitTorusHom j' := by
    rw [hgT, hgS]
    have h1 : (GroupScheme.baseChange (Spec.algebraMap F L)).map (M.genericTorusMap T i) ≫
        fL.hom =
        (GroupScheme.baseChange (Spec.algebraMap F L)).map (CommGroupScheme.groupHom τ.hom) ≫
        (GroupScheme.baseChange (Spec.algebraMap F L)).map (N.genericTorusMap S j) := by
      rw [Functor.mapIso_hom, ← Functor.map_comp, hf, Functor.map_comp]
    rw [Category.assoc, h1]
    change _ = CommGroupScheme.groupHom ((eT'.hom ≫ τL.hom ≫ eS'.inv) ≫ eS'.hom) ≫ _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hGL : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap F L)).obj G) :=
    connectedReductiveFieldExtensionStatement F L G hG
  have hHL : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap F L)).obj H) :=
    connectedReductiveFieldExtensionStatement F L H hH
  let : IsAffineHom ((GroupScheme.baseChange (Spec.algebraMap F L)).obj G).X.hom :=
    hGL.isAffineHom
  let : IsAffineHom ((GroupScheme.baseChange (Spec.algebraMap F L)).obj H).X.hom :=
    hHL.isAffineHom
  have hPL := MA.isRootDatumOf_genericSplitTorusHom i' hP
  have hQL := NA.isRootDatumOf_genericSplitTorusHom j' hQ
  have hiL := MA.isMaximalTorus_genericSplitTorusHom i' himax
  have hjL := NA.isMaximalTorus_genericSplitTorusHom j' hjmax
  obtain ⟨e, he, -⟩ := exists_rootDatumEquiv_of_torusCompatibleIso hGL hHL
    (isSplitTorus_splitTorus I) (isSplitTorus_splitTorus I') hiL hjL fL σ hsq hPL hQL
  let eqv : RootPairing.Equiv Q P := CoordinateRootDatum.equivOfFieldRealizationEquiv L Q P e
  have heqv : ∀ m : I' → ℤ, σ.hom ≫ splitTorus.exponentCharacter _ I' m =
      splitTorus.exponentCharacter _ I (eqv.weightMap m) := by
    intro m
    rw [← he, ← CoordinateRootDatum.fieldRealizationEquiv_weightMap L Q m,
      ← CoordinateRootDatum.fieldRealizationEquiv_weightMap L P]
    change _ = (CoordinateRootDatum.fieldRealizationEquiv L P).weightMap
      ((CoordinateRootDatum.fieldRealizationEquiv L P).symm.weightMap (e.weightMap _))
    exact ((CoordinateRootDatum.fieldRealizationEquiv L P).weightEquiv.apply_symm_apply _).symm
  -- the pinned isomorphism theorem over `A`
  obtain ⟨b⟩ := SplitExistence.nonempty_base_int P
  let b' : Q.Base := b.map eqv.symm
  have hsupp : ∀ k : J', k ∈ b'.support ↔ eqv.indexEquiv k ∈ b.support := by
    classical
    intro k
    rw [RootPairing.Base.support_map_eq, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hak⟩
      have hk : eqv.indexEquiv k = a := by
        rw [← hak]
        exact Equiv.apply_symm_apply _ a
      rw [hk]
      exact ha
    · intro h
      exact ⟨eqv.indexEquiv k, h, Equiv.symm_apply_apply _ k⟩
  let X : ∀ a : b.support, CommRingCat.of A ≃ₗ[CommRingCat.of A]
      splitTorus.exponentWeightSpace I MA.group i' (P.root a) := fun a => (hlinesP a).some.symm
  let Y : ∀ a : b'.support, CommRingCat.of A ≃ₗ[CommRingCat.of A]
      splitTorus.exponentWeightSpace I' NA.group j' (Q.root a) := fun a => (hlinesQ a).some.symm
  obtain ⟨φ, ⟨⟨τ'', hτ'', hτchar⟩, -⟩, -⟩ := affinePinnedIsomorphismTheorem A MA.group NA.group
    hMAr hNAr I I' i' j' J J' P Q hic himax hP hlinesP hjc hjmax hQ hlinesQ b b' X Y eqv hsupp
  -- the integral torus isomorphism has generic fibre `σ`
  have hbc : AffineSplitSurjection.baseChangeTorusHom (Spec.algebraMap A L) τ''.hom = σ.hom := by
    apply splitTorus.hom_ext_exponentCharacter
    intro m
    rw [heqv m]
    exact AffineSplitSurjection.baseChangeTorusHom_exponentCharacter (Spec.algebraMap A L)
      τ''.hom (V := ⊤) (by simp) (fun U _ x m => hτchar U x m) m
  -- the torus isomorphism as an isomorphism of torus models over `A`
  let τgrp : ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T).toGrp ≅
      ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S).toGrp :=
    { hom := CommGroupScheme.groupHom τ.hom
      inv := CommGroupScheme.groupHom τ.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom τ.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom τ.inv_hom_id }
  let TA := (torusSelfModel (K := F) T).baseChange A L
  let SA := (torusSelfModel (K := F) S).baseChange A L
  have hB : (GroupScheme.baseChange (Spec.algebraMap A L)).map τ''.hom =
      (GroupScheme.baseChange (Spec.algebraMap A L)).map eT.inv ≫ TA.genericIso.hom ≫
        (GroupScheme.baseChange (Spec.algebraMap F L)).map τgrp.hom ≫ SA.genericIso.inv ≫
        (GroupScheme.baseChange (Spec.algebraMap A L)).map eS.hom := by
    have h1 := congrArg CommGroupScheme.groupHom hbc
    have h2 : (splitTorus.baseChangeIso (Spec.algebraMap A L) I).inv ≫
        (GroupScheme.baseChange (Spec.algebraMap A L)).map τ''.hom ≫
        (splitTorus.baseChangeIso (Spec.algebraMap A L) I').hom =
        (splitTorus.baseChangeIso (Spec.algebraMap A L) I).inv ≫
        ((GroupScheme.baseChange (Spec.algebraMap A L)).map eT.inv ≫ TA.genericIso.hom ≫
        (GroupScheme.baseChange (Spec.algebraMap F L)).map τgrp.hom ≫ SA.genericIso.inv ≫
        (GroupScheme.baseChange (Spec.algebraMap A L)).map eS.hom) ≫
        (splitTorus.baseChangeIso (Spec.algebraMap A L) I').hom := h1
    simpa only [cancel_epi, cancel_mono] using h2
  let τA : ((CommGroupScheme.baseChange p).obj T).toGrp ≅
      ((CommGroupScheme.baseChange p).obj S).toGrp :=
    eT ≪≫ τ'' ≪≫ eS.symm
  let τAm : TA.Iso SA ((GroupScheme.baseChange (Spec.algebraMap F L)).mapIso τgrp) :=
    Iso.mk τA (by
      rw [Functor.mapIso_hom]
      change (GroupScheme.baseChange (Spec.algebraMap A L)).map (eT.hom ≫ τ''.hom ≫ eS.inv) ≫
        SA.genericIso.hom = _
      rw [Functor.map_comp, Functor.map_comp, hB]
      simp only [Category.assoc, Iso.hom_inv_id_map_assoc, Iso.inv_hom_id, Category.comp_id])
  -- descent of the torus isomorphism to `𝒪[F]`
  let τO := (Iso.valuationCoefficientEquiv (ValuativeRel.valuation F)
    (fixedFieldValuation F)).symm τAm
  have hτO : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map τO.iso.hom =
      CommGroupScheme.groupHom τ.hom := by
    have h := τO.generic_comm
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at h
    rw [Category.comp_id, Category.id_comp] at h
    exact h
  have hτOA : (GroupScheme.baseChange p).map τO.iso.hom = τA.hom := by
    have h := Iso.baseChange_valuationCoefficientEquiv_symm (ValuativeRel.valuation F)
      (fixedFieldValuation F) τAm
    exact congrArg (fun e => e.hom) h
  have hΦ : (GroupScheme.baseChange p).map i ≫ φ.hom =
      (GroupScheme.baseChange p).map (τO.iso.hom ≫ j) := by
    rw [Functor.map_comp, hτOA]
    have h : (eT.inv ≫ (GroupScheme.baseChange p).map i) ≫ φ.hom =
        τ''.hom ≫ eS.inv ≫ (GroupScheme.baseChange p).map j := hτ''
    change _ = (eT.hom ≫ τ''.hom ≫ eS.inv) ≫ (GroupScheme.baseChange p).map j
    rw [Category.assoc, Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]
  -- descent of the integral isomorphism along `Spec A → Spec 𝒪[F]`
  let U : Over (Spec (CommRingCat.of ↥𝒪[F])) := Over.mk p
  have : IsAffine U.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  have hfpqc := valuationInteger_fpqc (ValuativeRel.valuation F) (fixedFieldValuation F)
  have : Flat U.hom := hfpqc.2.1
  have : Surjective U.hom := hfpqc.1
  have : QuasiCompact U.hom := hfpqc.2.2
  have : Surjective p := hfpqc.1
  have himaxO : IsFibrewiseMaximalTorus i :=
    IsFibrewiseMaximalTorus.of_baseChange p hi
      ((IsFibrewiseMaximalTorus.iso_comp_iff (T' := splitTorus.commGroupScheme _ I)
        (T := (CommGroupScheme.baseChange p).obj T) eT.symm
        ((GroupScheme.baseChange p).map i)).mp himax)
  have : Finite (↥𝒪[F] ⧸ IsLocalRing.maximalIdeal ↥𝒪[F]) := inferInstanceAs (Finite 𝓀[F])
  have : IsAdicComplete (IsLocalRing.maximalIdeal ↥𝒪[F]) ↥𝒪[F] := by
    let := IsTopologicalAddGroup.rightUniformSpace F
    have := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  obtain ⟨Ψ, hΨ⟩ := exists_torusIso_of_cover ↥𝒪[F] (IsLocalRing.maximalIdeal ↥𝒪[F]) hMr i
    (τO.iso.hom ≫ j) hT hi himaxO U φ hΦ
  refine ⟨M.genericIso.symm ≪≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).mapIso Ψ ≪≫
    N.genericIso, ⟨Iso.mk Ψ ?_⟩, ?_⟩
  · simp
  · change ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map i ≫ M.genericIso.hom) ≫
        (M.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map Ψ.hom ≫
          N.genericIso.hom) =
      CommGroupScheme.groupHom τ.hom ≫
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ N.genericIso.hom)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, hΨ, Functor.map_comp,
      hτO, Category.assoc]

end Langlands.GroupScheme.IntegralModel
