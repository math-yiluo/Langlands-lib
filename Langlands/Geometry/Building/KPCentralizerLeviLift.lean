import Langlands.Geometry.Building.KPCentralizerApartmentLiftComparison
import Langlands.Geometry.Building.CentralizerDatumBaseChange
import Langlands.Geometry.Building.KPUnramifiedComparisonLeviContainment
import Langlands.BruhatTits.SpecialCompact.LeviApartmentRestriction
import Langlands.GroupScheme.Absolute.SplitTorusDynamicDescent
import Langlands.GroupScheme.SubgroupFunctor.IntersectionNormalizer
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.Geometry.Building.KPLeviRestrictedBuildingData
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadLevi
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerIndependenceProof
import Langlands.Geometry.Building.ApartmentClassGaloisComparison
import Langlands.Geometry.Building.KPLocalMoyPrasadGroupPropertiesProof

/-! # Special-torus lifts of `Z` from special-torus lifts of `G`

Let `P` be building data of `G` over a nonarchimedean local field `F`, with maximal split torus
`S` and `Z = Z_G(S)`, and let `K = F^ur`. A special torus `T` of `G` containing `S` is also a
special torus of `Z`. For a special-torus lift `LG` of the building of `G` on `T`, the module
builds a special-torus lift `LG.centralizerLift` of the building of `Z` on the same torus. Its
apartment class is the restriction of the class of `LG` to the Levi `Z_K = Z_{G_K}(ξ)` of a
generic cocharacter `ξ` of `S`, and its centralizer datum has the same centralizer torus
`C = Z_{G_K}(T_K)` as `LG`, with the inclusion `C → G_K` factored through `Z_K`. As a consequence,
`j⁻¹(G(F) ∩ G(K)_{LG.e y, r})` is computed by the centralizer lift, both for the standard and
for the minimal congruent Moy–Prasad groups. In particular
`Z(F)_r = j⁻¹(G(F) ∩ G(K)ᵐᶜ_{LG.e y, r})` for every `y` and `r`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open Langlands.BruhatTits.SpecialCompact
open scoped NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

local notation "PZ" => P.centralizerParahoricBuilding
local notation "bK" => algebraBaseMap F (UnramifiedClosure F)

attribute [local instance] centralizerAffineHom

private instance leviLiftExtendedAffineHom
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) M).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd M.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

variable (P) in
theorem centralizer_j_mono : Mono P.centralizer.j := by
  let : Mono P.centralizer.j.hom.hom := P.centralizer.isRepresentedBy.1
  exact (Grp.forget _).mono_of_mono_map (inferInstanceAs (Mono P.centralizer.j.hom.hom))

namespace UnramifiedComparisonTorus

variable (t : P.UnramifiedComparisonTorus)

theorem range_iT_le_torusCentralizer :
    SubgroupFunctor.range t.iT ≤ torusCentralizer P.i :=
  range_le_torusCentralizer_of_factor P.i t.iT (CommGroupScheme.groupHom t.f) t.factor

/-- The special torus `T` of `G` factors through `Z = Z_G(S)`, since `T` is commutative and
contains `S`. -/
def centralizerFactor : t.T.toGrp ⟶ P.centralizer.Z :=
  P.centralizer.isRepresentedBy.factorHom t.iT t.range_iT_le_torusCentralizer

@[simp]
theorem centralizerFactor_comp : t.centralizerFactor ≫ P.centralizer.j = t.iT :=
  P.centralizer.isRepresentedBy.factorHom_comp t.iT t.range_iT_le_torusCentralizer

theorem groupHom_f_comp_centralizerFactor :
    CommGroupScheme.groupHom t.f ≫ t.centralizerFactor = (PZ).i := by
  have := P.centralizer_j_mono
  apply (cancel_mono P.centralizer.j).mp
  rw [Category.assoc, centralizerFactor_comp, t.factor]
  change P.i = P.centralizer.s ≫ P.centralizer.j
  rw [P.centralizer.comp_eq]

theorem centralizerFactor_isClosedSubgroup : IsClosedSubgroup t.centralizerFactor :=
  IsClosedSubgroup.of_comp P.centralizer.isClosedSubgroup
    (by rw [t.centralizerFactor_comp]; exact t.isClosedSubgroup)

theorem centralizerFactor_isMaximalSplitTorus :
    IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange bK).obj t.T)
      ((GroupScheme.baseChange bK).map t.centralizerFactor) := by
  apply IsMaximalSplitTorus.of_comp (IsClosedSubgroup.baseChange bK P.centralizer.isClosedSubgroup)
  rw [← Functor.map_comp, t.centralizerFactor_comp]
  exact t.isMaximalSplitTorus

/-- A special torus of `G` containing `S`, viewed as a special torus of `Z = Z_G(S)`. -/
def toCentralizer : (PZ).UnramifiedComparisonTorus where
  T := t.T
  iT := t.centralizerFactor
  f := t.f
  factor := t.groupHom_f_comp_centralizerFactor
  isClosedSubgroup := t.centralizerFactor_isClosedSubgroup
  isMaximalSplitTorus := t.centralizerFactor_isMaximalSplitTorus

/-- `T_K → Z_K → G_K` is `T_K → G_K`. -/
theorem toCentralizer_upstairsInclusion_comp :
    t.toCentralizer.upstairsInclusion ≫ (GroupScheme.baseChange bK).map P.centralizer.j =
      t.upstairsInclusion := by
  change (GroupScheme.baseChange bK).map t.centralizerFactor ≫ _ = _
  rw [← Functor.map_comp, t.centralizerFactor_comp]

end UnramifiedComparisonTorus

set_option maxHeartbeats 4000000 in
/-- Every special torus admits an apartment lift (the proof of
`exists_unramifiedApartmentLift`, for a given special torus). -/
theorem UnramifiedComparisonTorus.nonempty_apartmentLift (P : ParahoricBuildingData G)
    (t : P.UnramifiedComparisonTorus) : Nonempty t.ApartmentLift := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨T, iT, f, hf, hiTc, hiT⟩ := t
  have := mono_of_isMaximalSplitTorus hiT
  have hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G) :=
    connectedReductiveFieldExtensionStatement F (inertiaFixedField F) G P.isConnectedReductive
  obtain ⟨D, C, h6⟩ := UnramifiedBuildingDescent.exists_omegaCompatible
    (unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit)
    quasiSplitIntegerApartmentExistence iT hGK hiT
  have hE : RelativeRoot.HasOppositeFactorPairs
      (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT) :=
    (RelativeRoot.hasRankOneFactorization_iff_hasOppositeFactorPairs _
      hiT.isSplitSubtorus.1).mp
      (rootRankOneFactorization (inertiaFixedField F) (baseChanged F (inertiaFixedField F) G)
        hGK _ _ hiT)
  obtain ⟨DS, CS, h6S, hcar, hinj, hnorm⟩ :=
    unramifiedValuationDescent F G P.isConnectedReductive P.S P.i P.isMaximalSplitTorus T iT
      f hf hiT hE D C h6
  have hDS : DS = P.apartment :=
    omegaCompatibleApartmentUniqueness F G P.isConnectedReductive P.S P.i
      P.isMaximalSplitTorus P.centralizer DS P.apartment
      (h6S.of_centralizerDatum P.centralizer) P.isOmegaCompatible
  subst hDS
  let fixed : D.Apartment → Prop := fun x =>
    ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      RootFunctionFamily.galoisAction F (inertiaFixedField F) T G σ x.val = x.val
  let φ : D.Apartment → RootFunctionFamily P.S G := fun x =>
    torusFieldRestrictedRootFunctionFamily (k := F) (K := inertiaFixedField F)
      P.isMaximalSplitTorus.isSplitSubtorus.1 hiT.isSplitSubtorus.1 hE
      (D.isRootDatumValuation_of_mem x.mem)
      ((CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f)
  exact ⟨{
    apartment := D
    centralizer := C
    isOmegaCompatible := h6
    oppositeFactorPairs := hE
    e := UnramifiedBuildingDescent.descentPoint P.toValuationBuildingData fixed φ hcar
    fixed := UnramifiedBuildingDescent.descentPoint_fixed P.toValuationBuildingData fixed φ hcar
    restrict := UnramifiedBuildingDescent.descentPoint_val P.toValuationBuildingData fixed φ hcar
    normalizer := UnramifiedBuildingDescent.descentPoint_normalizer'
      hGK hiT C h6 P.toValuationBuildingData fixed φ hcar hinj hnorm }⟩

namespace UnramifiedComparisonTorus

variable (t : P.UnramifiedComparisonTorus) (ξ : cocharacterLattice P.S)

/-- The cocharacter `ξ_K` of `S_K`, viewed as a cocharacter of `T_K`. -/
def leviCocharacter : cocharacterLattice t.upstairsTorus :=
  cocharacterLattice.baseChange bK P.S ξ ≫ (CommGroupScheme.baseChange bK).map t.f

theorem groupHom_leviCocharacter_comp :
    CommGroupScheme.groupHom (t.leviCocharacter ξ) ≫ t.upstairsInclusion =
      CommGroupScheme.groupHom (cocharacterLattice.baseChange bK P.S ξ) ≫
        (GroupScheme.baseChange bK).map P.i := by
  change (CommGroupScheme.groupHom (cocharacterLattice.baseChange bK P.S ξ) ≫
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange bK).map t.f)) ≫
    (GroupScheme.baseChange bK).map t.iT = _
  rw [Category.assoc]
  change CommGroupScheme.groupHom (cocharacterLattice.baseChange bK P.S ξ) ≫
    ((GroupScheme.baseChange bK).map (CommGroupScheme.groupHom t.f) ≫
      (GroupScheme.baseChange bK).map t.iT) = _
  rw [← Functor.map_comp, t.factor]

/-- For a generic cocharacter `ξ` of `S`, the dynamic centralizer of `ξ` in `G_K` is `Z_K`. -/
theorem isRepresentedBy_dynamicCentralizer_leviCocharacter (hξ : IsGenericCocharacter P.i ξ) :
    (Dynamic.centralizer (CommGroupScheme.groupHom (t.leviCocharacter ξ) ≫
      t.upstairsInclusion)).IsRepresentedBy
        ((GroupScheme.baseChange bK).map P.centralizer.j) := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let : ConnectedSpace G.X.left := P.isConnectedReductive.connectedSpace
  rw [t.groupHom_leviCocharacter_comp, cocharacterLattice.groupHom_baseChange_dynamic,
    ← Dynamic.baseChangeCocharacter_comp, Dynamic.centralizer_baseChange,
    P.isMaximalSplitTorus.isSplitSubtorus.1.dynamicCentralizer_eq_torusCentralizer P.i ξ hξ]
  exact P.centralizer.isRepresentedBy.baseChange bK

end UnramifiedComparisonTorus

variable (P) in
/-- `S` has a generic cocharacter. -/
theorem exists_isGenericCocharacter : ∃ ξ : cocharacterLattice P.S, IsGenericCocharacter P.i ξ := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  exact P.isMaximalSplitTorus.1.1.exists_genericCocharacter P.i

variable (P) in
/-- A chosen generic cocharacter of `S`. -/
def genericCocharacter : cocharacterLattice P.S :=
  P.exists_isGenericCocharacter.choose

theorem genericCocharacter_isGeneric : IsGenericCocharacter P.i P.genericCocharacter :=
  P.exists_isGenericCocharacter.choose_spec

variable (P) in
/-- `Z_K` is connected reductive. -/
theorem centralizer_baseChange_isConnectedReductive :
    IsConnectedReductive (baseChanged F (UnramifiedClosure F) P.centralizer.Z) :=
  connectedReductiveFieldExtensionStatement F (UnramifiedClosure F) P.centralizer.Z
    (PZ).isConnectedReductive

namespace UnramifiedComparisonTorus

namespace ApartmentLift

/-- A lift with its apartment class replaced by an equal class and its centralizer datum
replaced by an `ω`-compatible one; the lifted points keep their root functions. -/
def withApartment {Q : ParahoricBuildingData G} {t : Q.UnramifiedComparisonTorus}
    (L : t.ApartmentLift)
    (A : KPApartmentData t.upstairsInclusion
      (IntegerValuation.order (MaximalUnramified.valuation F)))
    (hA : L.apartment = A) (C : CentralizerDatum t.upstairsInclusion)
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) A C) :
    t.ApartmentLift where
  apartment := A
  centralizer := C
  isOmegaCompatible := h6
  oppositeFactorPairs := L.oppositeFactorPairs
  e y := ⟨(L.e y).val, hA ▸ (L.e y).mem⟩
  fixed := L.fixed
  restrict := L.restrict
  normalizer := by
    obtain ⟨A', C', h6', hE', e', fixed', restrict', normalizer'⟩ := L
    subst hA
    exact normalizer'

variable {t : P.UnramifiedComparisonTorus} (LG : t.ApartmentLift)

local notation "jK" => (GroupScheme.baseChange bK).map P.centralizer.j

/-- The Levi building data of `Z_K = Z_{G_K}(ξ)`, `ξ` a generic cocharacter of `S`, inside the
building data of the lift `LG`. -/
def centralizerLeviData :
    MaximalUnramified.BuildingData F (baseChanged F (UnramifiedClosure F) P.centralizer.Z) :=
  haveI : Smooth (baseChanged F (UnramifiedClosure F) G).X.hom :=
    LG.buildingData.isConnectedReductive.smooth
  haveI : ConnectedSpace (baseChanged F (UnramifiedClosure F) G).X.left :=
    LG.buildingData.isConnectedReductive.connectedSpace
  haveI : Smooth (baseChanged F (UnramifiedClosure F) P.centralizer.Z).X.hom :=
    (centralizer_baseChange_isConnectedReductive P).smooth
  LG.buildingData.leviBuildingData (t.leviCocharacter P.genericCocharacter) jK
    (t.isRepresentedBy_dynamicCentralizer_leviCocharacter _ genericCocharacter_isGeneric)
    t.toCentralizer.upstairsInclusion t.toCentralizer_upstairsInclusion_comp
    (IsClosedSubgroup.baseChange bK P.centralizer.isClosedSubgroup)
    (centralizer_baseChange_isConnectedReductive P) t.toCentralizer.isMaximalSplitTorus

/-- **The centralizer lift of a lift.** The special-torus lift of the building of `Z` on the
torus `T` of `LG` whose apartment class is the Levi restriction of that of `LG` and whose
centralizer datum is that of `LG`, factored through `Z_K`. -/
def centralizerLift : t.toCentralizer.ApartmentLift :=
  let L' := Classical.choice (nonempty_apartmentLift (PZ) t.toCentralizer)
  L'.withApartment LG.centralizerLeviData.apartment
    (IntegerValuation.IsOmegaCompatible.eq_of_isMaximalSplitTorus_of_centralizers
      L'.isOmegaCompatible LG.centralizerLeviData.isOmegaCompatible
      (centralizer_baseChange_isConnectedReductive P) t.toCentralizer.isMaximalSplitTorus)
    LG.centralizerLeviData.centralizer LG.centralizerLeviData.isOmegaCompatible

/-- The Levi restriction of a lifted point is `Gal(K/F)`-fixed. -/
theorem leviRestricted_galois_fixed (y : P.Apartment)
    (σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F) :
    RootFunctionFamily.galoisAction F (UnramifiedClosure F) t.toCentralizer.T P.centralizer.Z σ
        (leviRestrictedRootFunctionFamily t.toCentralizer.upstairsInclusion jK (LG.e y).val) =
      leviRestrictedRootFunctionFamily t.toCentralizer.upstairsInclusion jK (LG.e y).val := by
  have hroots : ∀ b, characterLattice.galoisRepresentation F (UnramifiedClosure F)
      t.toCentralizer.T σ⁻¹ b ∈ relativeRoots t.toCentralizer.upstairsInclusion ↔
        b ∈ relativeRoots t.toCentralizer.upstairsInclusion :=
    fun b => mem_roots_galois_iff F (UnramifiedClosure F) t.toCentralizer.iT σ⁻¹ b
  apply RootFunctionFamily.ext
  intro a m
  rw [RootFunctionFamily.galoisAction_apply]
  by_cases ha : a ∈ relativeRoots t.toCentralizer.upstairsInclusion
  · rw [leviRestrictedRootFunctionFamily_apply _ _ _ _ ((hroots a).2 ha),
      leviRestrictedRootFunctionFamily_apply _ _ _ _ ha,
      ← rationalConjugate_map F (UnramifiedClosure F) P.centralizer.j σ⁻¹ m]
    have h := congrArg (fun φ : RootFunctionFamily _ _ => φ a (rationalPoints.map jK m))
      (LG.fixed y σ)
    rw [RootFunctionFamily.galoisAction_apply] at h
    exact h
  · rw [leviRestrictedRootFunctionFamily_apply_not_mem _ _ _ _ (fun h => ha ((hroots a).1 h)),
      leviRestrictedRootFunctionFamily_apply_not_mem _ _ _ _ ha]

/-- The point of the centralizer lift is the Levi restriction of every lifted point. -/
theorem centralizerLift_e_val (y : P.Apartment) :
    (LG.centralizerLift.e P.centralizerBuildingPoint).val =
      leviRestrictedRootFunctionFamily t.toCentralizer.upstairsInclusion jK (LG.e y).val := by
  let x : LG.centralizerLift.apartment.Apartment :=
    ⟨leviRestrictedRootFunctionFamily t.toCentralizer.upstairsInclusion jK (LG.e y).val,
      Set.mem_image_of_mem (leviRestrictedRootFunctionFamily t.toCentralizer.upstairsInclusion jK)
        (LG.e y).mem⟩
  exact (congrArg KPApartmentData.Apartment.val
    (centralizerLift_eq_e_of_fixed LG.centralizerLift x
      (fun σ => LG.leviRestricted_galois_fixed y σ))).symm

/-- **Centralizer restriction of Moy–Prasad groups.** Let `Zf` be a family of subgroups of
`C(K)`, where `C = Z_{G_K}(T_K)` is the centralizer torus of `LG.buildingData`. Suppose that
`moyPrasadWith Zf` satisfies the Levi intersection at `x = LG.e y`. Then the preimage in `Z(F)`
of `moyPrasadWith Zf x r ⊆ G(K)` equals the preimage of the subgroup `moyPrasadWith Zf` of
`Z(K)` of the centralizer lift at its point. -/
theorem comap_centralizer_moyPrasadWith
    (Zf : ℝ≥0 → Subgroup (rationalPoints LG.buildingData.centralizer.Z)) (y : P.Apartment)
    (r : ℝ≥0)
    (hLevi : ∀ ν : RealTorusSpace.V LG.buildingData.S,
      LG.buildingData.pairingLeviSpan ν ⊓ LG.buildingData.moyPrasadWith Zf (LG.e y) r =
        LG.buildingData.torusImageWith Zf r ⊔
          LG.buildingData.rootFiltrationSpan (LG.e y) (LG.buildingData.zeroPairingRoots ν) r) :
    ((LG.buildingData.moyPrasadWith Zf (LG.e y) r).comap
        (rationalExtend F (UnramifiedClosure F) G)).comap (rationalPoints.map P.centralizer.j) =
      (LG.centralizerLift.buildingData.moyPrasadWith Zf
          (LG.centralizerLift.e P.centralizerBuildingPoint) r).comap
        (rationalExtend F (UnramifiedClosure F) P.centralizer.Z) := by
  have : Smooth (baseChanged F (UnramifiedClosure F) G).X.hom :=
    LG.buildingData.isConnectedReductive.smooth
  have : ConnectedSpace (baseChanged F (UnramifiedClosure F) G).X.left :=
    LG.buildingData.isConnectedReductive.connectedSpace
  have : Smooth (baseChanged F (UnramifiedClosure F) P.centralizer.Z).X.hom :=
    (centralizer_baseChange_isConnectedReductive P).smooth
  have hK := LG.buildingData.comap_moyPrasadWith_eq_leviBuildingData_of_val
    (t.leviCocharacter P.genericCocharacter) jK
    (t.isRepresentedBy_dynamicCentralizer_leviCocharacter _ genericCocharacter_isGeneric)
    t.toCentralizer.upstairsInclusion t.toCentralizer_upstairsInclusion_comp
    (IsClosedSubgroup.baseChange bK P.centralizer.isClosedSubgroup)
    (centralizer_baseChange_isConnectedReductive P) t.toCentralizer.isMaximalSplitTorus
    Zf (LG.e y) (LG.centralizerLift.e P.centralizerBuildingPoint) (LG.centralizerLift_e_val y) r
    (hLevi _)
  have hcomm : (rationalExtend F (UnramifiedClosure F) G).comp
      (rationalPoints.map P.centralizer.j) =
      (rationalPoints.map jK).comp (rationalExtend F (UnramifiedClosure F) P.centralizer.Z) :=
    MonoidHom.ext fun z => rationalExtend_map F (UnramifiedClosure F) P.centralizer.j z
  rw [Subgroup.comap_comap, hcomm, ← Subgroup.comap_comap, hK]
  rfl

/-- The standard groups: `j⁻¹(G(F) ∩ G(K)_{x,r})` is computed by the centralizer lift. -/
theorem comap_centralizer_moyPrasad (y : P.Apartment) (r : ℝ≥0) :
    ((LG.buildingData.moyPrasad LG.centralizer_isTorus (LG.e y) r).comap
        (rationalExtend F (UnramifiedClosure F) G)).comap (rationalPoints.map P.centralizer.j) =
      (LG.centralizerLift.buildingData.moyPrasad LG.centralizerLift.centralizer_isTorus
          (LG.centralizerLift.e P.centralizerBuildingPoint) r).comap
        (rationalExtend F (UnramifiedClosure F) P.centralizer.Z) := by
  obtain ⟨-, -, -, -, -, hLevi, -, -⟩ :=
    MaximalUnramified.localMoyPrasadGroupProperties F _ LG.buildingData LG.centralizer_isTorus
  exact LG.comap_centralizer_moyPrasadWith
    (LG.buildingData.centralizerTorusFiltration LG.centralizer_isTorus) y r
    (fun ν => by exact hLevi ν (LG.e y) r)

/-- The minimal congruent groups: `j⁻¹(G(F) ∩ G(K)ᵐᶜ_{x,r})` is computed by the centralizer
lift. -/
theorem comap_centralizer_minimalCongruentMoyPrasad (y : P.Apartment) (r : ℝ≥0) :
    ((LG.buildingData.minimalCongruentMoyPrasad LG.centralizer_isTorus (LG.e y) r).comap
        (rationalExtend F (UnramifiedClosure F) G)).comap (rationalPoints.map P.centralizer.j) =
      (LG.centralizerLift.buildingData.minimalCongruentMoyPrasad
          LG.centralizerLift.centralizer_isTorus
          (LG.centralizerLift.e P.centralizerBuildingPoint) r).comap
        (rationalExtend F (UnramifiedClosure F) P.centralizer.Z) :=
  LG.comap_centralizer_moyPrasadWith
    (LG.buildingData.minimalCongruentTorusFiltration LG.centralizer_isTorus) y r
    (fun ν => LG.buildingData.minimalCongruentMoyPrasad_leviIntersection
      LG.centralizer_isTorus ν (LG.e y) r)

/-- **`Z(F)_r` from a lift of `G`.** For every special-torus lift `LG` of the building of `G`
and every point `y`, `Z(F)_r = j⁻¹(G(F) ∩ G(K)ᵐᶜ_{LG.e y, r})`. -/
theorem comap_centralizer_minimalCongruentMoyPrasad_eq (y : P.Apartment) (r : ℝ≥0) :
    ((LG.buildingData.minimalCongruentMoyPrasad LG.centralizer_isTorus (LG.e y) r).comap
        (rationalExtend F (UnramifiedClosure F) G)).comap (rationalPoints.map P.centralizer.j) =
      P.minimalCongruentCentralizerPoints r := by
  rw [LG.comap_centralizer_minimalCongruentMoyPrasad y r]
  exact minimalCongruentCentralizerIndependence F G P t.toCentralizer LG.centralizerLift r

end ApartmentLift

end UnramifiedComparisonTorus

end Langlands.Geometry.Building.ParahoricBuildingData
