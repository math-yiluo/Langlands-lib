import Langlands.Geometry.Building.KPMinimalCongruentCentralizerUnramifiedCases
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadOrderedFactorsProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadLieGradingProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof
import Langlands.Geometry.Building.KPUnramifiedRootBlockGaloisProof
import Langlands.Geometry.Building.KPUnramifiedCentralizerTorusGaloisProof
import Langlands.Geometry.Building.UnramifiedZeroCentralizer
import Langlands.Geometry.Building.UnramifiedSharpTorusConjugacyProof

/-! # The double-depth centralizer Moy–Prasad isomorphism over the unramified field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private local instance baseChangedAffineHom {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

private def lieAction {k K : Type u} [Field k] [Field K] [Algebra k K]
    (R : Type u) [CommRing R] [Algebra R K]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    (σ : K ≃ₐ[k] K) : GenericLie R (baseChanged k K H) →+ GenericLie R (baseChanged k K H) :=
  let e := (GenericLie.equiv R (baseChanged k K H)).toAddEquiv
  (e.trans ((Lie.baseChangeGaloisEquiv k K H σ).toAddEquiv.trans e.symm)).toAddMonoidHom

private theorem galoisCompatibility_congr {A V M : Type*} {S T : Type*}
    [SetLike S A] [SetLike T V] {U : S} {W : T}
    (φ : U → M) (q : W → M) {g g' : A} {X X' : V}
    (eg : g = g') (eX : X = X')
    (h : ∃ (hg : g ∈ U) (hX : X ∈ W), φ ⟨g, hg⟩ = q ⟨X, hX⟩) :
    ∃ (hg : g' ∈ U) (hX : X' ∈ W), φ ⟨g', hg⟩ = q ⟨X', hX⟩ := by
  subst g'
  subst X'
  exact h

private theorem MaximalUnramified.BuildingData.centralizerTorus_maximallySplit
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) :
    IsMaximallySplitMaximalTorus (T := B.centralizerTorus hT) B.centralizer.j := by
  let j : (B.centralizerTorus hT).toGrp ⟶ H := B.centralizer.j
  have hself : torusCentralizer j = SubgroupFunctor.range j :=
    le_antisymm
      ((torusCentralizer_le_of_factor j B.i B.centralizer.s B.centralizer.comp_eq).trans
        B.centralizer.isRepresentedBy.2.symm.le)
      (range_le_torusCentralizer j)
  exact ⟨isMaximalTorus_of_torusCentralizer_eq hT B.centralizer.isClosedSubgroup hself,
    B.S, B.i, B.centralizer.s, B.isMaximalSplitTorus, B.centralizer.comp_eq⟩

attribute [local instance] ParahoricBuildingData.centralizerAffineHom

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => (inertiaFixedField F)

omit [IsAffineHom G.X.hom] in
private theorem baseChangeUnramified_smooth
    {M : IntegralModel ↥𝒪[F] F G} (hM : M.IsSmooth) : M.baseChangeUnramified.IsSmooth := by
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) K :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  exact M.isSmooth_baseChange (fixedFieldIntegers F) K hM

private theorem lieAction_apply (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] (σ : K ≃ₐ[F] K)
    (X : GenericLie (fixedFieldIntegers F) (baseChanged F K H)) :
    lieAction (fixedFieldIntegers F) H σ X = genericLieGaloisConjugate H σ X := rfl

variable (P : ParahoricBuildingData G)

set_option maxHeartbeats 1000000 in
private theorem weaklyInduced_liftCentralizer
    (h : HasWeaklyInducedMaximallySplitTorus F G) :
    IsWeaklyInducedTorus F
      (P.centralizerUnramifiedApartmentLift.2.buildingData.centralizerTorus
        P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus) := by
  let L := P.centralizerUnramifiedApartmentLift.2
  let b := baseMap F K
  have hGK : IsConnectedReductive (baseChanged F K G) :=
    connectedReductiveFieldExtensionStatement F K G P.isConnectedReductive
  have hSK : IsSplitSubtorus (T := (CommGroupScheme.baseChange b).obj P.S)
      ((GroupScheme.baseChange b).map P.i) :=
    ⟨P.isMaximalSplitTorus.isSplitSubtorus.1.baseChange b,
      P.isMaximalSplitTorus.isSplitSubtorus.2.baseChange b⟩
  have hT := isMaximallySplitMaximalTorus_comp_centralizer hSK
    P.centralizer.isRepresentedBy_baseChange hGK L.buildingData.isConnectedReductive
    (L.buildingData.centralizerTorus_maximallySplit L.centralizer_isTorus)
  obtain ⟨T, i, hi, hW⟩ := h
  obtain ⟨D, C, d, π, hcov⟩ := simplyConnectedDerivedCoverExistence K _ hGK
  obtain ⟨_, _, e, _⟩ := unramifiedSharpTorusConjugacy F
    (baseChanged F K G) D C d π hcov _ T _ i hT hi
  exact IsWeaklyInducedTorus.of_iso F e hW

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem doubleDepth_of_parts
    (hFactors : UnramifiedMoyPrasadOrderedFactorsStatement.{u})
    (hGrading : UnramifiedMoyPrasadLieGradingStatement.{u})
    (hRoot : UnramifiedRootBlockGaloisStatement.{u})
    (hTorus : UnramifiedCentralizerTorusGaloisStatement.{u})
    (hAssembly : UnramifiedMoyPrasadAssemblyStatement.{u})
    (hZ : CentralizerModelStatement.{u}) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s)
    (hcase : (HasWeaklyInducedMaximallySplitTorus F G ∧ s ≤ 2 * r) ∨
      (s ≤ 2 * r ∧ 2 * r ≤ r + 1)) :
    MinimalCongruentCentralizerUnramifiedIsomorphismAt P hZ r s := by
  let L := P.centralizerUnramifiedApartmentLift.2
  have hs2 : s ≤ 2 * r := hcase.elim And.right And.left
  have halt : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus) ∨
      s ≤ r + 1 :=
    hcase.elim (fun h => Or.inl (weaklyInduced_liftCentralizer P h.1))
      (fun h => Or.inr (h.1.trans h.2))
  let Mr := (P.centralizerModel hZ r).baseChangeUnramified
  let Ms := (P.centralizerModel hZ s).baseChangeUnramified
  have hMr : Mr.IsSmooth := baseChangeUnramified_smooth (P.centralizerModel_isSmooth hZ r)
  have hMs : Ms.IsSmooth := baseChangeUnramified_smooth (P.centralizerModel_isSmooth hZ s)
  have hpr := P.centralizerModel_unramifiedIntegralPoints hZ r
  have hps := P.centralizerModel_unramifiedIntegralPoints hZ s
  have hTorusMap := @hTorus F _ _ _ _ P.centralizer.Z _ P.centralizerParahoricBuilding
    P.centralizerUnramifiedApartmentLift.1 L r s hr hrs hs2 halt
  have hRootMaps := @hRoot F _ _ _ _ P.centralizer.Z _ P.centralizerParahoricBuilding
    P.centralizerUnramifiedApartmentLift.1 L P.centralizerBuildingPoint
    r s hr hrs hs2 Mr Ms hMr hMs hpr hps
  -- Specialize assembly in stages to limit elaboration of the dependent types.
  have assembleOverField := @hAssembly hFactors hGrading F _ _ _ _
  have assembleAtLift := @assembleOverField _ _ L.buildingData L.centralizer_isTorus
    (L.e P.centralizerBuildingPoint) r s hr hrs hs2
  have assembleForModels := assembleAtLift Mr Ms hMr hMs hpr hps
  have assembleWithActions := assembleForModels (K ≃ₐ[F] K)
    (fun σ => (rationalConjugate F K P.centralizer.Z σ).toMonoidHom)
    (lieAction (fixedFieldIntegers F) P.centralizer.Z)
  have assembleWithTorus := assembleWithActions (by
    obtain ⟨φ, hsurj, hker, hgal⟩ := hTorusMap
    with_reducible
      refine ⟨φ, ?_⟩
      refine ⟨hsurj, ?_⟩
      refine ⟨hker, ?_⟩
      intro σ g X h
      exact galoisCompatibility_congr
        (U := L.buildingData.torusImageWith
          (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r)
        (W := (L.buildingData.minimalCongruentTorusLie L.centralizer_isTorus r).toAddSubgroup)
        (⇑φ) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
        (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K P.centralizer.Z σ)) _).symm
        (lieAction_apply P.centralizer.Z σ X).symm (hgal σ g X h))
  have hAssembled := assembleWithTorus (by
    obtain ⟨φ, hφ, hgal⟩ := hRootMaps
    with_reducible
      refine ⟨φ, hφ, ?_⟩
      intro σ a g X h
      refine Exists.imp ?_ (hgal σ a g X h)
      intro b hb
      exact galoisCompatibility_congr
        (U := L.buildingData.rootBlockSubgroup (L.e P.centralizerBuildingPoint) r b.1)
        (W := (Mr.lieLattice ⊓ L.buildingData.rootLieSpace b.1).toAddSubgroup)
        (⇑(φ b)) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
        (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K P.centralizer.Z σ)) _).symm
        (lieAction_apply P.centralizer.Z σ X).symm hb)
  obtain ⟨φ, hsurj, hker, hgal⟩ := hAssembled
  unfold MinimalCongruentCentralizerUnramifiedIsomorphismAt
    ParahoricBuildingData.unramifiedCentralizerMoyPrasad
    ParahoricBuildingData.unramifiedCentralizerLie
  with_reducible
    refine ⟨φ, hsurj, hker, ?_⟩
    intro σ g X h
    exact galoisCompatibility_congr
      (U := L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus
        (L.e P.centralizerBuildingPoint) r)
      (W := Mr.lieLattice.toAddSubgroup)
      (⇑φ) (fun Y => Multiplicative.ofAdd (QuotientAddGroup.mk Y))
      (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K P.centralizer.Z σ)) _)
      (lieAction_apply P.centralizer.Z σ X) (hgal σ g X h)

end LocalField

/-- **The double-depth centralizer Moy–Prasad isomorphism over `F^ur`** (KP Theorem 13.5.1 (1),
alternatives (1) and (3)). For `0 < r ≤ s`, if either a maximally split maximal torus of `G_K`
is weakly induced and `s ≤ 2r`, or `s ≤ 2r ≤ r + 1`, then assembling the Galois-equivariant
torus and root-block comparisons gives a surjection `Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s` with
kernel `Z(K)_{x₀,s}` commuting with every `σ ∈ Aut(K/F)`. -/
theorem minimalCongruentCentralizerUnramifiedDoubleDepthCase :
    MinimalCongruentCentralizerUnramifiedDoubleDepthCaseStatement.{u} := by
  intro F _ _ _ _ G _ P hZ r s hr hrs hcase
  exact doubleDepth_of_parts P unramifiedMoyPrasadOrderedFactors.{u}
    unramifiedMoyPrasadLieGrading.{u} unramifiedRootBlockGalois.{u}
    unramifiedCentralizerTorusGalois.{u}
    unramifiedMoyPrasadAssemblyStatement.{u} hZ r s hr hrs hcase

end Langlands.Geometry.Building
