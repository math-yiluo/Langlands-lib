import Langlands.Geometry.Building.KPMoyPrasadCongruenceEquivariance
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadTransport
import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Equivariance of the congruence Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private theorem inversePointImage {K : Type u} [Field K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} (θ : G ≅ H)
    {J : Subgroup (rationalPoints G)} {J' : Subgroup (rationalPoints H)}
    (h : J.map (rationalPoints.map θ.hom) = J') :
    J'.map (rationalPoints.map θ.inv) = J := by
  have hcomp : (rationalPoints.map θ.inv).comp (rationalPoints.map θ.hom) = MonoidHom.id _ :=
    MonoidHom.ext (rationalPoints.map_iso_inv_hom θ.symm)
  rw [← h, Subgroup.map_map, hcomp, Subgroup.map_id]

private theorem modelMapImages {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {M : IntegralModel R K G} {N : IntegralModel R K H} {θ : G ≅ H}
    (forward : M.Hom N θ.hom) (backward : N.Hom M θ.inv) :
    M.integralPoints.map (rationalPoints.map θ.hom) = N.integralPoints ∧
      M.lieLattice.map (GenericLie.map R θ.hom) = N.lieLattice := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact forward.map_mem_integralPoints hg
    · intro g hg
      exact ⟨rationalPoints.map θ.inv g, backward.map_mem_integralPoints hg,
        rationalPoints.map_iso_inv_hom θ g⟩
  · apply le_antisymm forward.map_lieLattice_le
    intro X hX
    refine ⟨GenericLie.map R θ.inv X, backward.map_lieLattice_le (Submodule.mem_map_of_mem hX), ?_⟩
    rw [← GenericLie.map_comp, θ.inv_hom_id, GenericLie.map_id]

private theorem truncatedCongruenceCommutes
    {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {N M : IntegralModel R K G} {N' M' : IntegralModel R K H} {f : G ⟶ H}
    (forward : N.Hom N' f) (hN : N.IsSmooth) (hN' : N'.IsSmooth) {n m : ℕ+}
    (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n) (hL' : N'.lieLatticeAt m ≤ M'.lieLatticeAt n)
    (hden : (M.lieLatticeAt n).map (GenericLie.map R f) ≤ M'.lieLatticeAt n)
    {J : Subgroup (rationalPoints G)} {J' : Subgroup (rationalPoints H)}
    {Lr Ls : Submodule R (GenericLie R G)} {Lr' Ls' : Submodule R (GenericLie R H)}
    (hJ : J = N.congruenceSubgroupAt n) (hr : Lr = N.lieLatticeAt n) (hs : Ls = M.lieLatticeAt n)
    (hJ' : J' = N'.congruenceSubgroupAt n) (hr' : Lr' = N'.lieLatticeAt n)
    (hs' : Ls' = M'.lieLatticeAt n) :
    MoyPrasadHom.Commutes (rationalPoints.map f) (GenericLie.map R f).toAddMonoidHom
      (MoyPrasadHom.ofTruncatedCongruenceLieHom hN hnm hm hL hJ hr hs)
      (MoyPrasadHom.ofTruncatedCongruenceLieHom hN' hnm hm hL' hJ' hr' hs') := by
  subst J J' Lr Lr' Ls Ls'
  intro g g' hg X Y hY hX
  have hg' : g' = forward.congruenceSubgroupMap n g := Subtype.ext hg
  subst g'
  obtain ⟨Z, hZ⟩ := Submodule.Quotient.mk_surjective
    ((N.lieLatticeAt m).comap (N.lieLatticeAt n).subtype)
    (Multiplicative.toAdd (N.congruenceLieHom hN hnm hm g))
  have hnum : (N.lieLatticeAt n).map (GenericLie.map R f) ≤ N'.lieLatticeAt n := by
    rw [IntegralModel.lieLatticeAt, IntegralModel.lieLatticeAt, Submodule.map_smul'']
    exact Submodule.smul_le.mpr fun _ hi _ hz =>
      Submodule.smul_mem_smul hi (forward.map_lieLattice_le hz)
  let Z' : N'.lieLatticeAt n :=
    ⟨GenericLie.map R f Z, hnum (Submodule.mem_map_of_mem Z.property)⟩
  have hZ' : (Submodule.Quotient.mk Z' : N'.congruenceLieQuotient n m) =
      Multiplicative.toAdd (N'.congruenceLieHom hN' hnm hm (forward.congruenceSubgroupMap n g)) := by
    have hnat := congrArg Multiplicative.toAdd
      (DFunLike.congr_fun (forward.congruenceLieHom_naturality hN hN' hnm hm) g)
    change Multiplicative.toAdd (N'.congruenceLieHom hN' hnm hm (forward.congruenceSubgroupMap n g)) =
      forward.congruenceLieQuotientMap n m (Multiplicative.toAdd (N.congruenceLieHom hN hnm hm g)) at hnat
    rw [hnat, ← hZ]
    rfl
  have hX' := congrArg Multiplicative.toAdd hX
  change Multiplicative.toAdd (IntegralModel.truncatedCongruenceLieHom hN hnm hm hL g) =
    (Submodule.Quotient.mk (X : N.lieLatticeAt n) : N.truncatedCongruenceLieQuotient M n) at hX'
  rw [IntegralModel.truncatedCongruenceLieHom_apply, ← hZ] at hX'
  change (Submodule.Quotient.mk Z : N.truncatedCongruenceLieQuotient M n) =
    (Submodule.Quotient.mk X : N.truncatedCongruenceLieQuotient M n) at hX'
  have hZX : ((Z : GenericLie R G) - X) ∈ M.lieLatticeAt n :=
    (Submodule.Quotient.eq ((M.lieLatticeAt n).comap (N.lieLatticeAt n).subtype)).mp hX'
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (IntegralModel.truncatedCongruenceLieHom hN' hnm hm hL'
      (forward.congruenceSubgroupMap n g)) =
    (Submodule.Quotient.mk (Y : N'.lieLatticeAt n) : N'.truncatedCongruenceLieQuotient M' n)
  rw [IntegralModel.truncatedCongruenceLieHom_apply, ← hZ']
  change (Submodule.Quotient.mk Z' : N'.truncatedCongruenceLieQuotient M' n) =
    (Submodule.Quotient.mk Y : N'.truncatedCongruenceLieQuotient M' n)
  apply (Submodule.Quotient.eq ((M'.lieLatticeAt n).comap (N'.lieLatticeAt n).subtype)).mpr
  change GenericLie.map R f Z - (Y : GenericLie R H) ∈ M'.lieLatticeAt n
  rw [hY, LinearMap.toAddMonoidHom_coe, ← map_sub]
  exact hden (Submodule.mem_map_of_mem hZX)

private theorem commutes_of_lift
    {Γ V ΓK VK : Type u} [Group Γ] [AddCommGroup V] [Group ΓK] [AddCommGroup VK]
    {J J' : Subgroup Γ} {JK JK' : Subgroup ΓK}
    {Lr Ls Lr' Ls' : AddSubgroup V} {LKr LKs LKr' LKs' : AddSubgroup VK}
    {φ : MoyPrasadHom J Lr Ls} {φ' : MoyPrasadHom J' Lr' Ls'}
    {φK : MoyPrasadHom JK LKr LKs} {φK' : MoyPrasadHom JK' LKr' LKs'}
    {f : Γ →* Γ} {d : V →+ V} {fK : ΓK →* ΓK} {dK : VK →+ VK}
    {e : Γ →* ΓK} {l : V →+ VK}
    (hf : ∀ g, e (f g) = fK (e g)) (hd : ∀ X, l (d X) = dK (l X))
    (hJ : ∀ g ∈ J, e g ∈ JK) (hJ' : ∀ g ∈ J', e g ∈ JK')
    (hL : ∀ X ∈ Lr, l X ∈ LKr) (hL' : ∀ X ∈ Lr', l X ∈ LKr')
    (hden : ∀ X, l X ∈ LKs' → X ∈ Ls')
    (hComp : MoyPrasadHom.Commutes e l φ φK) (hComp' : MoyPrasadHom.Commutes e l φ' φK')
    (hSquare : MoyPrasadHom.Commutes fK dK φK φK') :
    MoyPrasadHom.Commutes f d φ φ' := by
  intro g g' hg X Y hY hX
  let gK : JK := ⟨e g, hJ g g.property⟩
  let gK' : JK' := ⟨e g', hJ' g' g'.property⟩
  let XK : LKr := ⟨l X, hL X X.property⟩
  let YK : LKr' := ⟨l Y, hL' Y Y.property⟩
  have hgK : (gK' : ΓK) = fK gK := (congrArg e hg).trans (hf g)
  have hYK : (YK : VK) = dK XK := (congrArg l hY).trans (hd X)
  obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (φ' g'))
  let ZK : LKr' := ⟨l Z, hL' Z Z.property⟩
  have hvalueXK := hComp g gK rfl X XK rfl hX
  have hvalueYK := hSquare gK gK' hgK XK YK hYK hvalueXK
  have hvalueZK := hComp' g' gK' rfl Z ZK rfl (Multiplicative.toAdd.injective hZ.symm)
  have hquot : (QuotientAddGroup.mk ZK : LKr' ⧸ LKs'.addSubgroupOf LKr') =
      QuotientAddGroup.mk YK :=
    congrArg Multiplicative.toAdd (hvalueZK.symm.trans hvalueYK)
  have hdiffK :=
    (QuotientAddGroup.eq_iff_sub_mem (N := LKs'.addSubgroupOf LKr')).mp hquot
  change l (Z : V) - l (Y : V) ∈ LKs' at hdiffK
  rw [← map_sub] at hdiffK
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (φ' g') = QuotientAddGroup.mk Y
  rw [← hZ]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (hden _ hdiffK)

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "A" => fixedFieldIntegers F

variable {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]

private theorem unramifiedDepthPointImage
    {B B' : MaximalUnramified.BuildingData F H} (hT : IsTorus B.centralizer.Z)
    (hT' : IsTorus B'.centralizer.Z) {θ : H ≅ H} {x : B.Apartment} {x' : B'.Apartment}
    (hxx' : B.AutomorphismMapsPoint B' θ x x') (t : ℝ≥0) :
    (B.minimalCongruentMoyPrasad hT x t).map (rationalPoints.map θ.hom) =
      B'.minimalCongruentMoyPrasad hT' x' t := by
  obtain ⟨g, e, he, hx⟩ := hxx'
  let ψ := θ ≪≫ H.innerIso g
  let y := B.apartmentComparison B' e ψ he x
  have hy : B'.apartmentMap x' = g⁻¹ • B'.apartmentMap y := by
    dsimp only [y]
    rw [← B.buildingComparison_apartmentMap B' e ψ he x, hx, inv_smul_smul]
  rw [← B'.minimalCongruentMoyPrasad_map_conj hT' g⁻¹ y x' hy t,
    ← B.map_minimalCongruentMoyPrasad_comparison B' e ψ he hT hT' x t, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun k => ?_
  change rationalPoints.map θ.hom k =
    (MulAut.conj g⁻¹) (rationalPoints.map (θ.hom ≫ (H.innerIso g).hom) k)
  rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  simp [mul_assoc]

omit [IsAffineHom H.X.hom] in
private theorem unramifiedModelHom {θ : H ⟶ H} {M N : IntegralModel A K H}
    (hM : M.IsSmooth) (hpoints : M.integralPoints.map (rationalPoints.map θ) ≤ N.integralPoints) :
    Nonempty (M.Hom N θ) :=
  IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
    H H θ M N hM (fun g hg => hpoints ⟨g, hg, rfl⟩)

private theorem unramifiedModelLie_le {M N : IntegralModel A K H}
    (hM : M.IsSmooth) (hpoints : M.integralPoints ≤ N.integralPoints) :
    M.lieLattice ≤ N.lieLattice := by
  obtain ⟨identity⟩ := unramifiedModelHom (F := F) (θ := 𝟙 H) hM (by
    rintro _ ⟨g, hg, rfl⟩
    rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    exact hpoints hg)
  exact identity.lieLattice_le_of_id

private theorem depthFloor {r a : ℝ≥0} {n : ℕ+} (ha : a < 1) (hr : r = a + (n : ℕ)) :
    ⌊r⌋₊ = (n : ℕ) := by
  rw [hr, Nat.floor_add_natCast bot_le, Nat.floor_eq_zero.mpr ha, zero_add]

end Unramified

set_option maxHeartbeats 1200000 in
private theorem unramifiedCongruenceEquivariance :
    UnramifiedMoyPrasadCongruenceEquivarianceStatement.{u} := by
  intro F _ _ _ _ H _ B B' hT hT' θ x x' hxx' r s _ _ φ φ' hφ hφ'
  have hpoint := unramifiedDepthPointImage (F := F) hT hT' hxx'
  have hlie (t : ℝ≥0) : (B.moyPrasadDepthLie hT x t).map (GenericLie.map (fixedFieldIntegers F) θ.hom) =
      B'.moyPrasadDepthLie hT' x' t := by
    let N := B.moyPrasadDepthModel hT x t
    let N' := B'.moyPrasadDepthModel hT' x' t
    have hp : N.model.integralPoints.map (rationalPoints.map θ.hom) = N'.model.integralPoints := by
      rw [N.points_eq, N'.points_eq, hpoint t]
    obtain ⟨forward⟩ := unramifiedModelHom (F := F) N.smooth hp.le
    obtain ⟨backward⟩ := unramifiedModelHom (F := F) N'.smooth (inversePointImage θ hp).le
    exact (modelMapImages forward backward).2
  refine ⟨fun t _ => ⟨hpoint t, hlie t⟩, ?_⟩
  obtain ⟨⟨a, n, ha, hr, _, _, N, M, hJ, hR, hS, hL⟩, rfl⟩ := hφ
  obtain ⟨⟨a', n', ha', hr', _, _, N', M', hJ', hR', hS', hL'⟩, rfl⟩ := hφ'
  have hn : n = n' := Subtype.ext ((depthFloor ha hr).symm.trans (depthFloor ha' hr'))
  subst n'
  have haa' : a = a' := add_right_cancel (hr.symm.trans hr')
  subst a'
  have hp : N.model.integralPoints.map (rationalPoints.map θ.hom) = N'.model.integralPoints := by
    rw [N.points_eq, N'.points_eq, hpoint a]
  obtain ⟨forward⟩ := unramifiedModelHom (F := F) N.smooth hp.le
  have hden : (M.model.lieLatticeAt n).map (GenericLie.map (fixedFieldIntegers F) θ.hom) ≤
      M'.model.lieLatticeAt n := by
    rw [← hS, ← hS', hlie s]
  exact truncatedCongruenceCommutes forward N.smooth N'.smooth
    (show n ≤ n + n from by change (n : ℕ) ≤ ((n + n : ℕ+) : ℕ); rw [PNat.add_coe]; omega)
    (by rw [PNat.add_coe, two_mul]) hL hL' hden hJ hR hS hJ' hR' hS'

private theorem unramifiedCongruenceCommutes
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
    {B B' : MaximalUnramified.BuildingData F H}
    {hT : IsTorus B.centralizer.Z} {hT' : IsTorus B'.centralizer.Z}
    {θ : H ≅ H} {x : B.Apartment} {x' : B'.Apartment}
    (hxx' : B.AutomorphismMapsPoint B' θ x x')
    {r s : ℝ≥0} (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s)
    {φ : B.UnramifiedMoyPrasadHom hT x r s} {φ' : B'.UnramifiedMoyPrasadHom hT' x' r s}
    (hφ : B.IsMoyPrasadCongruenceHom hT x (r := r) (s := s) φ)
    (hφ' : B'.IsMoyPrasadCongruenceHom hT' x' (r := r) (s := s) φ') :
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom)
      (GenericLie.map (fixedFieldIntegers F) θ.hom).toAddMonoidHom φ φ' :=
  (@unramifiedCongruenceEquivariance F _ _ _ _ H _ B B' hT hT' θ x x' hxx' r s hrs hRange
    φ φ' hφ hφ').2

section Base

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "Fur" => inertiaFixedField F
local notation "Our" => fixedFieldIntegers F

private theorem baseChangeAffineHom : IsAffineHom (baseChanged F Fur G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F Fur))
  infer_instance

set_option allowUnsafeReducibility true in
attribute [local irreducible] GroupScheme.baseChange CommGroupScheme.baseChange

private local instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom :=
  baseChangeAffineHom

private theorem baseChangeDifferential (f : G ⟶ G) (X : GenericLie ↥𝒪[F] G) :
    GenericLie.baseChangeMap ↥𝒪[F] Our Fur G (GenericLie.map ↥𝒪[F] f X) =
      GenericLie.map Our ((GroupScheme.baseChange (algebraBaseMap F Fur)).map f)
        (GenericLie.baseChangeMap ↥𝒪[F] Our Fur G X) := by
  simp only [GenericLie.map_apply, GenericLie.baseChangeMap_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (fun z => (GenericLie.equiv Our (baseChanged F Fur G)).symm (Additive.ofMul z))
    (Lie.kernelFieldExtension_target (K := Fur) f (GenericLie.equiv ↥𝒪[F] G X).toMul)

private theorem baseModelImages
    {θ : G ≅ G} {M M' : IntegralModel ↥𝒪[F] F G}
    (hM : M.IsSmooth) (hM' : M'.IsSmooth)
    (hp : M.baseChangeUnramified.integralPoints.map
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F Fur)).mapIso θ).hom) =
        M'.baseChangeUnramified.integralPoints) :
    M.integralPoints.map (rationalPoints.map θ.hom) = M'.integralPoints ∧
      M.lieLattice.map (GenericLie.map ↥𝒪[F] θ.hom) = M'.lieLattice := by
  have hp' := inversePointImage ((GroupScheme.baseChange (algebraBaseMap F Fur)).mapIso θ) hp
  obtain ⟨forward⟩ := IntegralModel.unramifiedSmoothHomExtension F G G θ.hom M M' hM
    (fun g hg => hp.le ⟨g, hg, rfl⟩)
  obtain ⟨backward⟩ := IntegralModel.unramifiedSmoothHomExtension F G G θ.inv M' M hM'
    (fun g hg => hp'.le ⟨g, hg, rfl⟩)
  exact modelMapImages forward backward

private theorem baseChangeLie_mem_of_upstairs
    {M : IntegralModel ↥𝒪[F] F G} {N : IntegralModel Our Fur (baseChanged F Fur G)}
    (hN : N.IsSmooth) (hp : N.integralPoints ≤ M.baseChangeUnramified.integralPoints)
    (X : GenericLie ↥𝒪[F] G) (hX : GenericLie.baseChangeMap ↥𝒪[F] Our Fur G X ∈ N.lieLattice) :
    X ∈ M.lieLattice :=
  (IntegralModel.baseChangeMap_mem_lieLattice_baseChangeUnramified_iff M X).mp
    (unramifiedModelLie_le (F := F) hN hp hX)

set_option maxHeartbeats 1500000 in
private theorem baseCongruenceFromLift
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (θ : G ≅ G) (x x' : P.Apartment) {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    (hxx' : L.buildingData.AutomorphismMapsPoint L.buildingData
      ((GroupScheme.baseChange (algebraBaseMap F Fur)).mapIso θ) (L.e x) (L.e x'))
    {r s : ℝ≥0} (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s)
    (hpt : (P.moyPrasadModel hG hP h x' s).baseChangeUnramified.integralPoints =
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x') s)
    {φ : P.BaseMoyPrasadHom hG hP h x r s} {φ' : P.BaseMoyPrasadHom hG hP h x' r s}
    {φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s}
    {φK' : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x') r s}
    (hφK : L.buildingData.IsMoyPrasadCongruenceHom L.centralizer_isTorus (L.e x)
      (r := r) (s := s) φK)
    (hφK' : L.buildingData.IsMoyPrasadCongruenceHom L.centralizer_isTorus (L.e x')
      (r := r) (s := s) φK')
    (hComp : P.IsUnramifiedMoyPrasadCompatible hG hP h x L (r := r) (s := s) φ φK)
    (hComp' : P.IsUnramifiedMoyPrasadCompatible hG hP h x' L (r := r) (s := s) φ' φK') :
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom) (GenericLie.map ↥𝒪[F] θ.hom).toAddMonoidHom
      φ φ' := by
  let θK := (GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).mapIso θ
  have hSquare := @unramifiedCongruenceCommutes F _ _ _ _
    (baseChanged F (UnramifiedClosure F) G) _
    L.buildingData L.buildingData L.centralizer_isTorus L.centralizer_isTorus
    θK (L.e x) (L.e x') hxx' r s hrs hRange φK φK' hφK hφK'
  let N := L.buildingData.moyPrasadDepthModel L.centralizer_isTorus (L.e x') s
  let M := P.moyPrasadModel hG hP h x' s
  have hp : N.model.integralPoints = M.baseChangeUnramified.integralPoints :=
    N.points_eq.trans hpt.symm
  refine commutes_of_lift
    (J := P.minimalCongruentMoyPrasad h x r) (J' := P.minimalCongruentMoyPrasad h x' r)
    (JK := L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)
    (JK' := L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x') r)
    (Lr := (P.moyPrasadLie hG hP h x r).toAddSubgroup)
    (Ls := (P.moyPrasadLie hG hP h x s).toAddSubgroup)
    (Lr' := (P.moyPrasadLie hG hP h x' r).toAddSubgroup)
    (Ls' := M.lieLattice.toAddSubgroup)
    (LKr := (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) r).toAddSubgroup)
    (LKs := (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) s).toAddSubgroup)
    (LKr' := (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x') r).toAddSubgroup)
    (LKs' := N.model.lieLattice.toAddSubgroup)
    (φ := φ) (φ' := φ') (φK := φK) (φK' := φK')
    (f := rationalPoints.map θ.hom) (fK := rationalPoints.map θK.hom)
    (d := (GenericLie.map ↥𝒪[F] θ.hom).toAddMonoidHom)
    (dK := (GenericLie.map Our θK.hom).toAddMonoidHom) (e := rationalExtend F Fur G)
    (l := GenericLie.baseChangeMap ↥𝒪[F] Our Fur G)
    (rationalExtend_map F Fur θ.hom) (baseChangeDifferential θ.hom)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hSquare
  · exact hComp.1 r
  · exact hComp'.1 r
  · exact hComp.2.1 r
  · exact hComp'.2.1 r
  · exact baseChangeLie_mem_of_upstairs (M := M) (N := N.model) N.smooth hp.le
  · exact hComp.2.2
  · exact hComp'.2.2

set_option maxHeartbeats 1500000 in
private theorem congruenceHomInLiftElim
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    {r s : ℝ≥0} {φ : P.BaseMoyPrasadHom hG hP h x r s} {p : Prop}
    (hφ : P.IsMoyPrasadCongruenceHomInLift hG hP h x L (r := r) (s := s) φ)
    (k : ∀ (φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s),
      L.buildingData.IsMoyPrasadCongruenceHom L.centralizer_isTorus (L.e x)
        (r := r) (s := s) φK →
      P.IsUnramifiedMoyPrasadCompatible hG hP h x L (r := r) (s := s) φ φK → p) :
    p :=
  Exists.elim hφ fun φK hp => k φK hp.1 hp.2

set_option maxHeartbeats 1500000 in
private theorem baseCongruenceCommutes
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (θ : G ≅ G) (x x' : P.Apartment) {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    (hxx' : L.buildingData.AutomorphismMapsPoint L.buildingData
      ((GroupScheme.baseChange (algebraBaseMap F Fur)).mapIso θ) (L.e x) (L.e x'))
    {r s : ℝ≥0} (hrs : r ≤ s) (hRange : MoyPrasadCongruenceRange r s)
    (hpt : (P.moyPrasadModel hG hP h x' s).baseChangeUnramified.integralPoints =
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x') s)
    {φ : P.BaseMoyPrasadHom hG hP h x r s} {φ' : P.BaseMoyPrasadHom hG hP h x' r s}
    (hφ : P.IsMoyPrasadCongruenceHomInLift hG hP h x L (r := r) (s := s) φ)
    (hφ' : P.IsMoyPrasadCongruenceHomInLift hG hP h x' L (r := r) (s := s) φ') :
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom) (GenericLie.map ↥𝒪[F] θ.hom).toAddMonoidHom
      φ φ' :=
  congruenceHomInLiftElim P hG hP h x L (r := r) (s := s) (φ := φ) hφ fun φK hφK hComp =>
    congruenceHomInLiftElim P hG hP h x' L (r := r) (s := s) (φ := φ') hφ' fun φK' hφK' hComp' =>
      baseCongruenceFromLift P hG hP h θ x x' L hxx' (r := r) (s := s) hrs hRange hpt
        (φ := φ) (φ' := φ') (φK := φK) (φK' := φK') hφK hφK' hComp hComp'

set_option maxHeartbeats 1100000 in
private theorem baseCongruenceEquivariance : BaseMoyPrasadCongruenceEquivarianceStatement.{u} := by
  intro hLift F _ _ _ _ G _ P hG hP h θ x x' hxx' r s hrs hRange φ φ' hφ hφ'
  let K := inertiaFixedField F
  let L := P.unramifiedApartmentLift.2
  let θK := (GroupScheme.baseChange (algebraBaseMap F K)).mapIso θ
  have hxx'K : L.buildingData.AutomorphismMapsPoint L.buildingData θK (L.e x) (L.e x') :=
    hLift F G P hP θ x x' hxx' _ _ L L
  have hpoints := unramifiedDepthPointImage (F := F) L.centralizer_isTorus L.centralizer_isTorus hxx'K
  refine ⟨?_, ?_⟩
  · intro t _
    have hpt : (P.moyPrasadModel hG hP h x t).baseChangeUnramified.integralPoints.map
        (rationalPoints.map θK.hom) =
        (P.moyPrasadModel hG hP h x' t).baseChangeUnramified.integralPoints := by
      rw [P.moyPrasadModel_unramifiedIntegralPoints, P.moyPrasadModel_unramifiedIntegralPoints]
      exact hpoints t
    have himages := baseModelImages (θ := θ) (P.moyPrasadModel_isSmooth hG hP h x t)
      (P.moyPrasadModel_isSmooth hG hP h x' t) hpt
    refine ⟨?_, himages.2⟩
    rw [← P.moyPrasadModel_integralPoints hG hP h x t,
      ← P.moyPrasadModel_integralPoints hG hP h x' t]
    exact himages.1
  · change P.IsMoyPrasadCongruenceHomInLift hG hP h x L (r := r) (s := s) φ at hφ
    change P.IsMoyPrasadCongruenceHomInLift hG hP h x' L (r := r) (s := s) φ' at hφ'
    exact baseCongruenceCommutes P hG hP h θ x x' (t := P.unramifiedApartmentLift.1) L
      hxx'K (r := r) (s := s) hrs hRange
      (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x' s)
      (φ := φ) (φ' := φ') hφ hφ'

end Base

/-- Equivariance of the specified congruence comparison in KP Theorem 13.5.1(2),
with unramified lift transport as a premise for the base field. -/
theorem moyPrasadCongruenceEquivariance : MoyPrasadCongruenceEquivarianceStatement.{u} :=
  ⟨unramifiedCongruenceEquivariance, baseCongruenceEquivariance⟩

end Langlands.Geometry.Building
