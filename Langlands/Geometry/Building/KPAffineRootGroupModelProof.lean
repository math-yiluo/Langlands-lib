import Langlands.Geometry.Building.KPMoyPrasadModelStatements
import Langlands.Geometry.Building.KPRootGroupLiftIndependence
import Langlands.Geometry.Building.RootModelUnramifiedLattice
import Langlands.Geometry.Building.SpecialTorusExistenceProof
import Langlands.Geometry.Building.UnramifiedValuationDescentProof
import Langlands.BruhatTits.IntegralModels.UnramifiedFixedSubsetModels
import Langlands.BruhatTits.IntegralModels.UnramifiedRecoveredTorusClause
import Langlands.BruhatTits.IntegralModels.IntegralRootRepresentativeModel
import Langlands.BruhatTits.IntegralModels.IntegralTorusFullRootData
import Langlands.GroupScheme.IntegralModel.ClosedUnramifiedPoints
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.LocalUnramifiedTwistDescent
import Langlands.GroupScheme.Rational.RootPointLieBaseChange
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Proof: the root models `𝒰_ψ` over the integers of `F`

This module proves `AffineRootGroupModelStatement` (Kaletha–Prasad 9.4.5 and Lemma 9.4.6) as
`affineRootGroupModel`. For an affine root `ψ` with gradient `α`, choose a special-torus
apartment lift `L₀` and a zero `z₀` of `ψ`. The model `𝒰_ψ` is the root model of `α` in the
descended full fixer model of the point `L₀.e z₀`, relative to the closed split torus extending
`S` (`exists_rootGroupModel`). Its points over the integers of `K` are
`U_α(K) ∩ G(K)^1 ∩ G(K)_{L₀.e z₀}`; by `rootGroupPoints_inf_oneStabilizer_eq_of_eval_eq_zero`
(module `KPRootGroupLiftIndependence`) this group is the same for every lift `L` and every zero
`z` of `ψ`. Its points over `𝒪[F]` are `U_{α,z₀,0} = U_ψ`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

private instance affineRootGroupModelAffineHom {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- If `q : U → G` represents the root subgroup functor of `a`, then its image on rational
points is the root group `U_a(k)`. -/
theorem range_rationalPoints_map_eq_rootGroupPoints {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G U : GroupScheme (Spec (CommRingCat.of k))}
    (i : S.toGrp ⟶ G) (a : characterLattice S) (q : U ⟶ G)
    (hq : (RelativeRoot.subgroup i a).IsRepresentedBy q) :
    (rationalPoints.map q).range = rootGroupPoints i a := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    change rationalPoints.map q x ∈ (RelativeRoot.subgroup i a).carrier (Over.mk (𝟙 _))
    rw [← hq.2]
    exact ⟨x, rfl⟩
  · intro hg
    change g ∈ (RelativeRoot.subgroup i a).carrier (Over.mk (𝟙 _)) at hg
    rw [← hq.2] at hg
    obtain ⟨x, hx⟩ := hg
    exact ⟨x, hx⟩

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}

/-- **The root model at a lifted point.** For a special-torus apartment lift `L`, a point `y`
of the apartment of `P`, a relative root `a` and a representative `q : U → G` of its root
subgroup, there is a smooth model of `U` over `𝒪[F]` with geometrically connected fibres whose
points over the integers of `K` are the points of `U(K)` whose image in `G(K)` lies in
`G(K)^1 ∩ G(K)_{L.e y}`. It is the root model of `a` relative to the closed split torus
extending `S` in the descended full fixer model of `L.e y`. -/
theorem exists_rootGroupModel {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    (y : P.Apartment) (a : relativeRoots P.i)
    (U : GroupScheme (Spec (CommRingCat.of F))) (q : U ⟶ G)
    (hq : (RelativeRoot.subgroup P.i a.val).IsRepresentedBy q) :
    ∃ M : IntegralModel 𝒪[F] F U, M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      ∀ x : rationalPoints (baseChanged F (UnramifiedClosure F) U),
        x ∈ M.baseChangeUnramified.integralPoints ↔
          rationalPoints.map
              ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map q) x ∈
            L.buildingData.oneStabilizer (L.buildingData.apartmentMap (L.e y)) := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have ha : a.val ≠ 0 := a.2.1
  let B := recoveredFixedPointModels L.apartment P.isConnectedReductive
    t.isMaximalSplitTorus L.centralizer L.isOmegaCompatible (L.e y) (L.fixed y)
  let A := B.lowerApartmentTorus L.centralizer L.isOmegaCompatible
    P.isMaximalSplitTorus t.factor
  let AFull := A.toFullIntegralSplitTorusData
    (B.lowerApartmentTorus_isClosedSplit L.centralizer L.isOmegaCompatible
      P.isMaximalSplitTorus t.factor).1
  let : Smooth B.lower.full.group.X.hom := B.lower.full_smooth
  obtain ⟨M, hM, hMc, φ, hφ⟩ := AFull.exists_model_of_rootRepresentative a.val ha U q hq
  refine ⟨M, hM, hMc, fun x => ?_⟩
  have h := M.mem_baseChangeUnramified_integralPoints_iff
    (baseChangeCoeffEquiv F (UnramifiedClosure F) U x)
  rw [MulEquiv.symm_apply_apply] at h
  rw [h, IntegralModel.hasIntegralCoordinates_iff_map_mem_baseChangeUnramified φ hφ x,
    B.recovery.full_integralPoints_eq, B.full_integralPoints,
    Set.image_singleton, L.apartment.pointwiseFixer_singleton]

variable {t₀ : P.UnramifiedComparisonTorus} (L₀ : t₀.ApartmentLift) (a : relativeRoots P.i)
    {U : GroupScheme (Spec (CommRingCat.of F))} (q : U ⟶ G)
    (hq : (RelativeRoot.subgroup P.i a.val).IsRepresentedBy q)
    (M : IntegralModel 𝒪[F] F U) (y₀ : P.Apartment)
    (hM : ∀ x : rationalPoints (baseChanged F (UnramifiedClosure F) U),
      x ∈ M.baseChangeUnramified.integralPoints ↔
        rationalPoints.map
            ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map q) x ∈
          L₀.buildingData.oneStabilizer (L₀.buildingData.apartmentMap (L₀.e y₀)))

include hq in
/-- The image of `U(K)` in `G(K)` is the root group of `a_K`, written with the special torus of
any lift. -/
theorem range_baseChange_eq_rootGroupPoints (t : P.UnramifiedComparisonTorus) :
    (rationalPoints.map
        ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map q)).range =
      rootGroupPoints
        (CommGroupScheme.groupHom
          ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t.f) ≫
            t.upstairsInclusion)
        (characterLattice.baseChange (algebraBaseMap F (UnramifiedClosure F)) P.S a.val) := by
  rw [fieldFactorization (t := t)]
  exact range_rationalPoints_map_eq_rootGroupPoints _ _ _
    (RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F) P.i
      a.val hq)

include hq hM in
/-- **Points over the integers of `K`.** If the points of `M` over the integers of `K` are
described by the one-stabilizer of `L₀.e y₀`, then for every lift `L` and every `v ∈ V(S)` with
`a(v) = 0` their image in `G(K)` is the intersection of the image of `U(K)` with the
one-stabilizer of `L.e (v + y₀)`, `v + y₀` the translate of `y₀` by the class of `v`. -/
theorem map_baseChangeUnramified_integralPoints_eq {t : P.UnramifiedComparisonTorus}
    (L : t.ApartmentLift) (v : V P.S) (hv : eval P.S a.val v = 0) :
    M.baseChangeUnramified.integralPoints.map (rationalPoints.map
        ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map q)) =
      (rationalPoints.map
          ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map q)).range ⊓
        L.buildingData.oneStabilizer (L.buildingData.apartmentMap
          (L.e ((Submodule.Quotient.mk v : TranslationSpace P.i) +ᵥ y₀))) := by
  rw [range_baseChange_eq_rootGroupPoints a q hq t,
    ← L₀.rootGroupPoints_inf_oneStabilizer_eq_of_eval_eq_zero L a y₀ v hv,
    ← range_baseChange_eq_rootGroupPoints a q hq t₀]
  ext g
  rw [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, (hM x).mp hx⟩
  · rintro ⟨⟨x, rfl⟩, hg⟩
    exact ⟨x, (hM x).mpr hg, rfl⟩

include hq hM in
/-- **Points over `𝒪[F]`.** Under the same hypothesis, the image of the `𝒪[F]`-points of `M` in
`G(F)` is the filtration `U_{a,y₀,0}`. -/
theorem map_integralPoints_eq_filtration :
    M.integralPoints.map (rationalPoints.map q) = P.filtration y₀ a.val 0 := by
  have hrange := range_rationalPoints_map_eq_rootGroupPoints P.i a.val q hq
  ext g
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [L₀.filtration_zero_eq_comap a y₀, Subgroup.mem_comap, Subgroup.mem_inf,
      rationalExtend_map F (UnramifiedClosure F) q u]
    rw [M.integralPoints_eq_comap_baseChangeUnramified, SetLike.mem_coe, Subgroup.mem_comap] at hu
    refine ⟨?_, (hM _).mp hu⟩
    rw [← range_baseChange_eq_rootGroupPoints a q hq t₀]
    exact ⟨_, rfl⟩
  · intro hg
    have hgU : g ∈ rootGroupPoints P.i a.val := P.filtration_le_rootGroup y₀ a.val 0 hg
    rw [← hrange] at hgU
    obtain ⟨u, rfl⟩ := hgU
    rw [L₀.filtration_zero_eq_comap a y₀, Subgroup.mem_comap, Subgroup.mem_inf,
      rationalExtend_map F (UnramifiedClosure F) q u] at hg
    refine ⟨u, ?_, rfl⟩
    rw [M.integralPoints_eq_comap_baseChangeUnramified, SetLike.mem_coe, Subgroup.mem_comap]
    exact (hM _).mpr hg.2

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

/-- **KP 9.4.5: the root models `𝒰_ψ`.** For an affine root `ψ` with gradient `α` and a
representative `j : U → G` of the root subgroup of `α`, there is a smooth model `𝒰_ψ` of `U`
over `𝒪[F]` with geometrically connected fibres such that, for every special-torus apartment
lift `L` and every zero `z` of `ψ`, the image of its points over the integers of `K` is
`U_α(K) ∩ G(K)^1 ∩ G(K)_{L.e z}`, and the image of its `𝒪[F]`-points is `U_ψ`. -/
theorem affineRootGroupModel : AffineRootGroupModelStatement.{u} := by
  intro F _ _ _ _ G _ P _ ψ α hψ U j hj
  obtain ⟨t₀, ⟨L₀⟩⟩ := exists_unramifiedApartmentLift specialTorusExistence
    unramifiedValuationDescent P
  obtain ⟨z₀, hz₀⟩ := P.exists_affineRoot_eq_zero ψ
  obtain ⟨M, hMs, hMc, hM⟩ := L₀.exists_rootGroupModel z₀ α U j hj
  refine ⟨M, hMs, hMc, fun t L z hz => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := P.apartment.exists_mk_vadd_eq z₀ z
    have hαv : eval P.S α.val v = 0 := by
      rw [hv, AffineMap.map_vadd, hψ, rootForm_mk, hz₀, vadd_eq_add, add_zero] at hz
      exact hz
    rw [hv]
    exact L₀.map_baseChangeUnramified_integralPoints_eq α j hj M z₀ hM L v hαv
  · rw [L₀.map_integralPoints_eq_filtration α j hj M z₀ hM]
    change _ = P.apartment.affineRootGroup _ _
    rw [KPApartmentData.affineRootGroup_eq_filtration hψ z₀, hz₀]

end Langlands.Geometry.Building
