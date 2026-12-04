import Langlands.Geometry.Building.KPMoyPrasadCongruenceEquivariance
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadTransport
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Transport of Moy–Prasad depth groups, lattices, and comparison squares -/

noncomputable section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private theorem commutes_of_extension
    {Γ Γ' ΓK ΓK' V V' VK VK' : Type u}
    [Group Γ] [Group Γ'] [Group ΓK] [Group ΓK']
    [AddCommGroup V] [AddCommGroup V'] [AddCommGroup VK] [AddCommGroup VK']
    {J : Subgroup Γ} {J' : Subgroup Γ'} {JK : Subgroup ΓK} {JK' : Subgroup ΓK'}
    {Lr Ls : AddSubgroup V} {Lr' Ls' : AddSubgroup V'}
    {LrK LsK : AddSubgroup VK} {LrK' LsK' : AddSubgroup VK'}
    {φ : MoyPrasadHom J Lr Ls} {φ' : MoyPrasadHom J' Lr' Ls'}
    {φK : MoyPrasadHom JK LrK LsK} {φK' : MoyPrasadHom JK' LrK' LsK'}
    {f : Γ →* Γ'} {fK : ΓK →* ΓK'}
    {d : V →+ V'} {dK : VK →+ VK'}
    {extend : Γ →* ΓK} {extend' : Γ' →* ΓK'}
    {extendLie : V →+ VK} {extendLie' : V' →+ VK'}
    (hJ : ∀ g ∈ J, extend g ∈ JK) (hJ' : ∀ g ∈ J', extend' g ∈ JK')
    (hL : ∀ X ∈ Lr, extendLie X ∈ LrK) (hL' : ∀ X ∈ Lr', extendLie' X ∈ LrK')
    (hsource : MoyPrasadHom.Commutes extend extendLie φ φK)
    (htarget : MoyPrasadHom.Commutes extend' extendLie' φ' φK')
    (hK : MoyPrasadHom.Commutes fK dK φK φK')
    (hf : ∀ g : Γ, extend' (f g) = fK (extend g))
    (hd : ∀ X : V, extendLie' (d X) = dK (extendLie X))
    (hdesc : ∀ X : V', extendLie' X ∈ LsK' → X ∈ Ls') :
    MoyPrasadHom.Commutes f d φ φ' := by
  intro g g' hg X Y hY hX
  obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (φ' g'))
  have hZ' : φ' g' = Multiplicative.ofAdd (QuotientAddGroup.mk Z) :=
    (congrArg Multiplicative.ofAdd hZ).symm
  let gK : JK := ⟨extend g, hJ g g.2⟩
  let gK' : JK' := ⟨extend' g', hJ' g' g'.2⟩
  let XK : LrK := ⟨extendLie X, hL X X.2⟩
  let YK : LrK' := ⟨extendLie' Y, hL' Y Y.2⟩
  let ZK : LrK' := ⟨extendLie' Z, hL' Z Z.2⟩
  have hgK : (gK' : ΓK') = fK gK := by
    change extend' (g' : Γ') = fK (extend g)
    rw [hg, hf]
  have hYK : (YK : VK') = dK XK := by
    change extendLie' (Y : V') = dK (extendLie X)
    rw [hY, hd]
  have hYimage := hK gK gK' hgK XK YK hYK (hsource g gK rfl X XK rfl hX)
  have hZimage := htarget g' gK' rfl Z ZK rfl hZ'
  have hZY := congrArg Multiplicative.toAdd (hZimage.symm.trans hYimage)
  change QuotientAddGroup.mk ZK = QuotientAddGroup.mk YK at hZY
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] at hZY
  have hmem : (Z : V') - Y ∈ Ls' := hdesc _ (by
    rw [map_sub]
    exact hZY)
  refine hZ'.trans (congrArg Multiplicative.ofAdd ?_)
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
  exact hmem

private theorem map_lieLattice_of_inverse_homs
    {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {M : IntegralModel R K G} {N : IntegralModel R K H} {θ : G ≅ H}
    (φ : M.Hom N θ.hom) (ψ : N.Hom M θ.inv) :
    M.lieLattice.map (GenericLie.map R θ.hom) = N.lieLattice := by
  refine le_antisymm φ.map_lieLattice_le ?_
  intro Y hY
  refine ⟨GenericLie.map R θ.inv Y,
    ψ.map_lieLattice_le (Submodule.mem_map_of_mem hY), ?_⟩
  rw [← GenericLie.map_comp, θ.inv_hom_id, GenericLie.map_id]

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B B' : BuildingData F H)
  (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
  {θ : H ≅ H} {x : B.Apartment} {x' : B'.Apartment}

/-- The point transport relation identifies the minimal congruent depth groups at every depth. -/
theorem map_minimalCongruentMoyPrasad_of_mapsPoint
    (hθ : B.AutomorphismMapsPoint B' θ x x') (v : ℝ≥0) :
    (B.minimalCongruentMoyPrasad hT x v).map (rationalPoints.map θ.hom) =
      B'.minimalCongruentMoyPrasad hT' x' v := by
  obtain ⟨g, e, he, hx⟩ := hθ
  let α := θ ≪≫ H.innerIso g
  have hmap := B.map_minimalCongruentMoyPrasad_comparison B' e α he hT hT' x v
  have hy : B'.apartmentMap x' =
      g⁻¹ • B'.apartmentMap (B.apartmentComparison B' e α he x) := by
    rw [← B.buildingComparison_apartmentMap B' e α he x, hx, inv_smul_smul]
  rw [← B'.minimalCongruentMoyPrasad_map_conj hT' g⁻¹ _ x' hy v, ← hmap, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun k => ?_
  change rationalPoints.map θ.hom k =
    g⁻¹ * rationalPoints.map (θ.hom ≫ (H.innerIso g).hom) k * (g⁻¹)⁻¹
  rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  simp [mul_assoc]

/-- The differential of a point-transporting isomorphism identifies the depth Lie lattices. -/
theorem map_moyPrasadDepthLie_of_mapsPoint
    (hθ : B.AutomorphismMapsPoint B' θ x x') (v : ℝ≥0) :
    (B.moyPrasadDepthLie hT x v).map (GenericLie.map (fixedFieldIntegers F) θ.hom) =
      B'.moyPrasadDepthLie hT' x' v := by
  let M := B.moyPrasadDepthModel hT x v
  let N := B'.moyPrasadDepthModel hT' x' v
  have hpoints : M.model.integralPoints.map (rationalPoints.map θ.hom) =
      N.model.integralPoints := by
    rw [M.points_eq, N.points_eq]
    exact B.map_minimalCongruentMoyPrasad_of_mapsPoint B' hT hT' hθ v
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  obtain ⟨φ⟩ := hext H H θ.hom M.model N.model M.smooth fun g hg => by
    rw [← hpoints]
    exact ⟨g, hg, rfl⟩
  obtain ⟨ψ⟩ := hext H H θ.inv N.model M.model N.smooth fun g hg => by
    rw [← hpoints] at hg
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
    rw [← rationalPoints.map_comp_apply, θ.hom_inv_id]
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using hk
  exact map_lieLattice_of_inverse_homs φ ψ

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
set_option quotPrecheck false in
local notation "R" => ↥𝒪[F]
set_option quotPrecheck false in
local notation "L" => P.unramifiedApartmentLift.2
local notation "H" => baseChanged F K G

local instance equivarianceTransportBaseChangeAffine :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

private local instance : Algebra R O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower R O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- In the chosen lift, the Lie lattice of the lifted depth model is the Lie lattice
of the base-changed depth model. -/
theorem moyPrasadDepthLie_eq_baseChangeUnramified (x : P.Apartment) (v : ℝ≥0) :
    (L).buildingData.moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) v =
      (P.moyPrasadModel hG hP h x v).baseChangeUnramified.lieLattice := by
  let M := (L).buildingData.moyPrasadDepthModel (L).centralizer_isTorus ((L).e x) v
  let N := P.moyPrasadModel hG hP h x v
  have hN : N.baseChangeUnramified.IsSmooth :=
    N.isSmooth_baseChange O K (P.moyPrasadModel_isSmooth hG hP h x v)
  exact IntegralModel.lieLattice_eq_of_integralPoints_eq
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    M.smooth hN (M.points_eq.trans (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x v).symm)

private theorem mem_moyPrasadLie_of_unramified (x : P.Apartment) (v : ℝ≥0)
    (X : GenericLie R G)
    (hX : GenericLie.baseChangeMap R O K G X ∈
      (L).buildingData.moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) v) :
    X ∈ P.moyPrasadLie hG hP h x v := by
  rw [P.moyPrasadDepthLie_eq_baseChangeUnramified hG hP h x v] at hX
  exact (IntegralModel.baseChangeMap_mem_lieLattice_baseChangeUnramified_iff
    (P.moyPrasadModel hG hP h x v) X).mp hX

variable {θ : G ≅ G} {x x' : P.Apartment}

/-- Transport of the depth groups in the chosen lift gives a pair of inverse
extensions between the corresponding base-field depth models. -/
theorem moyPrasadModel_homs_of_unramified
    (hθ : P.AutomorphismMapsLiftedPoint θ x x' L L) (v : ℝ≥0) :
    Nonempty ((P.moyPrasadModel hG hP h x v).Hom (P.moyPrasadModel hG hP h x' v) θ.hom ×
      (P.moyPrasadModel hG hP h x' v).Hom (P.moyPrasadModel hG hP h x v) θ.inv) := by
  let M := P.moyPrasadModel hG hP h x v
  let N := P.moyPrasadModel hG hP h x' v
  let θK := (GroupScheme.baseChange (baseMap F K)).mapIso θ
  have hpoints : M.baseChangeUnramified.integralPoints.map (rationalPoints.map θK.hom) =
      N.baseChangeUnramified.integralPoints := by
    rw [P.moyPrasadModel_unramifiedIntegralPoints, P.moyPrasadModel_unramifiedIntegralPoints]
    exact (L).buildingData.map_minimalCongruentMoyPrasad_of_mapsPoint (L).buildingData
      (L).centralizer_isTorus (L).centralizer_isTorus hθ v
  obtain ⟨f⟩ := IntegralModel.unramifiedSmoothHomExtension F G G θ.hom M N
    (P.moyPrasadModel_isSmooth hG hP h x v) fun g hg => by
      rw [← hpoints]
      exact ⟨g, hg, rfl⟩
  obtain ⟨i⟩ := IntegralModel.unramifiedSmoothHomExtension F G G θ.inv N M
    (P.moyPrasadModel_isSmooth hG hP h x' v) fun g hg => by
      rw [← hpoints] at hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
      change rationalPoints.map θK.inv (rationalPoints.map θK.hom k) ∈ _
      rw [← rationalPoints.map_comp_apply, θK.hom_inv_id]
      simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using hk
  exact ⟨f, i⟩

private theorem baseChangeMap_mem_moyPrasadDepthLie (x : P.Apartment) (s : ℝ≥0) :
    ∀ X : GenericLie R G,
      GenericLie.baseChangeMap R O K G X ∈
        ((L).buildingData.moyPrasadDepthLie (L).centralizer_isTorus ((L).e x) s).toAddSubgroup →
      X ∈ (P.moyPrasadLie hG hP h x s).toAddSubgroup :=
  fun X hX => P.mem_moyPrasadLie_of_unramified hG hP h x s X hX

section Descent

private theorem descentAffineHom : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

set_option allowUnsafeReducibility true in
attribute [local irreducible] GroupScheme.baseChange CommGroupScheme.baseChange

private local instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom :=
  descentAffineHom

private theorem baseChangeDifferential (f : G ⟶ G) (X : GenericLie R G) :
    GenericLie.baseChangeMap R O K G (GenericLie.map R f X) =
      GenericLie.map O ((GroupScheme.baseChange (baseMap F K)).map f)
        (GenericLie.baseChangeMap R O K G X) := by
  simp only [GenericLie.map_apply, GenericLie.baseChangeMap_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (fun z => (GenericLie.equiv O (baseChanged F K G)).symm (Additive.ofMul z))
    (@Lie.kernelFieldExtension_target F K _ _ _ G G f (GenericLie.equiv R G X).toMul)

set_option maxHeartbeats 1500000 in
/-- The representative square in an apartment lift descends to the base field, given
descent of the depth-`s` lattice at the target point. The lift is arbitrary here. -/
private theorem commutes_of_unramified {t : P.UnramifiedComparisonTorus}
    (Λ : t.ApartmentLift) {r s : ℝ≥0}
    {φ : P.BaseMoyPrasadHom hG hP h x r s} {φ' : P.BaseMoyPrasadHom hG hP h x' r s}
    {φK : Λ.buildingData.UnramifiedMoyPrasadHom Λ.centralizer_isTorus (Λ.e x) r s}
    {φK' : Λ.buildingData.UnramifiedMoyPrasadHom Λ.centralizer_isTorus (Λ.e x') r s}
    (hφ : P.IsUnramifiedMoyPrasadCompatible hG hP h x Λ φ φK)
    (hφ' : P.IsUnramifiedMoyPrasadCompatible hG hP h x' Λ φ' φK')
    (hK : MoyPrasadHom.Commutes
      (rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map θ.hom))
      (GenericLie.map O ((GroupScheme.baseChange (baseMap F K)).map θ.hom)).toAddMonoidHom
      φK φK')
    (hdesc : ∀ X : GenericLie R G,
      GenericLie.baseChangeMap R O K G X ∈
        (Λ.buildingData.moyPrasadDepthLie Λ.centralizer_isTorus (Λ.e x') s).toAddSubgroup →
      X ∈ (P.moyPrasadLie hG hP h x' s).toAddSubgroup) :
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom)
      (GenericLie.map R θ.hom).toAddMonoidHom φ φ' := by
  refine commutes_of_extension
    (J := P.minimalCongruentMoyPrasad h x r) (J' := P.minimalCongruentMoyPrasad h x' r)
    (JK := Λ.buildingData.minimalCongruentMoyPrasad Λ.centralizer_isTorus (Λ.e x) r)
    (JK' := Λ.buildingData.minimalCongruentMoyPrasad Λ.centralizer_isTorus (Λ.e x') r)
    (Lr := (P.moyPrasadLie hG hP h x r).toAddSubgroup)
    (Ls := (P.moyPrasadLie hG hP h x s).toAddSubgroup)
    (Lr' := (P.moyPrasadLie hG hP h x' r).toAddSubgroup)
    (Ls' := (P.moyPrasadLie hG hP h x' s).toAddSubgroup)
    (LrK := (Λ.buildingData.moyPrasadDepthLie Λ.centralizer_isTorus (Λ.e x) r).toAddSubgroup)
    (LsK := (Λ.buildingData.moyPrasadDepthLie Λ.centralizer_isTorus (Λ.e x) s).toAddSubgroup)
    (LrK' := (Λ.buildingData.moyPrasadDepthLie Λ.centralizer_isTorus (Λ.e x') r).toAddSubgroup)
    (LsK' := (Λ.buildingData.moyPrasadDepthLie Λ.centralizer_isTorus (Λ.e x') s).toAddSubgroup)
    (φ := φ) (φ' := φ') (φK := φK) (φK' := φK')
    (f := rationalPoints.map θ.hom)
    (fK := rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map θ.hom))
    (d := (GenericLie.map R θ.hom).toAddMonoidHom)
    (dK := (GenericLie.map O ((GroupScheme.baseChange (baseMap F K)).map θ.hom)).toAddMonoidHom)
    (extend := rationalExtend F K G) (extend' := rationalExtend F K G)
    (extendLie := GenericLie.baseChangeMap R O K G)
    (extendLie' := GenericLie.baseChangeMap R O K G)
    ?_ ?_ ?_ ?_ ?_ ?_ hK (rationalExtend_map F K θ.hom) (baseChangeDifferential θ.hom) hdesc
  · exact hφ.1 r
  · exact hφ'.1 r
  · exact hφ.2.1 r
  · exact hφ'.2.1 r
  · exact hφ.2.2
  · exact hφ'.2.2

end Descent

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- A comparison square at the lifted points descends to the base field.
Compatibility with scalar extension is expressed on representatives. -/
theorem moyPrasadEquivariantAt_of_unramified {r s : ℝ≥0}
    (hθ : P.AutomorphismMapsLiftedPoint θ x x' L L)
    {φ : P.BaseMoyPrasadHom hG hP h x r s} {φ' : P.BaseMoyPrasadHom hG hP h x' r s}
    {φK : (L).buildingData.UnramifiedMoyPrasadHom (L).centralizer_isTorus ((L).e x) r s}
    {φK' : (L).buildingData.UnramifiedMoyPrasadHom (L).centralizer_isTorus ((L).e x') r s}
    (hφ : P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ φK)
    (hφ' : P.IsUnramifiedMoyPrasadCompatible hG hP h x' L φ' φK')
    (hK : MoyPrasadHom.Commutes
      (rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map θ.hom))
      (GenericLie.map O ((GroupScheme.baseChange (baseMap F K)).map θ.hom)).toAddMonoidHom
      φK φK') :
    P.MoyPrasadEquivariantAt hG hP h θ x x' r s φ φ' := by
  refine ⟨?_, ?_⟩
  · intro v _
    obtain ⟨f, i⟩ := P.moyPrasadModel_homs_of_unramified hG hP h hθ v
    constructor
    · rw [← P.moyPrasadModel_integralPoints hG hP h x v,
        ← P.moyPrasadModel_integralPoints hG hP h x' v]
      exact (IntegralModel.Iso.ofHoms f i).map_integralPoints
    · exact map_lieLattice_of_inverse_homs f i
  · exact P.commutes_of_unramified hG hP h L hφ hφ' hK
      (P.baseChangeMap_mem_moyPrasadDepthLie hG hP h x' s)

end ParahoricBuildingData

end Langlands.Geometry.Building
