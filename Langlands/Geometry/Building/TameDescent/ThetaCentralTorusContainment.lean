import Langlands.BruhatTits.IntegralModels.FacetTorusQuotient
import Langlands.BruhatTits.IntegralModels.UnramifiedPairApartmentTorus
import Langlands.Geometry.Building.TameDescent.QuotientRootDirections
import Langlands.Geometry.Building.TameDescent.ThetaCentralTorusModel
import Langlands.Geometry.Building.TameDescent.ThetaFixedCocharacters
import Langlands.GroupScheme.Rational.WeylTorusNorm
import Langlands.GroupScheme.Torus.FieldHomExtension

/-! # A conjugate of the original torus in the equivariantly lifted central torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {B : BuildingData F H} {Θ : Type u} [Group Θ]
    {θ : Θ →* Aut H} {ρ : Θ →* Equiv.Perm B.ReducedBuilding}

local notation "R" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "κ" => IsLocalRing.ResidueField R
local notation "bκ" => IntegralModel.residueBaseMap R
local notation "bK" => Spec.algebraMap R K
local notation "βκ" => CommGroupScheme.baseChange bκ
local notation "βK" => CommGroupScheme.baseChange bK
local notation "γκ" => GroupScheme.baseChange bκ
local notation "γK" => GroupScheme.baseChange bK

variable {S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}

private theorem splitTorus_hom_eq_of_residue_eq
    {U T : CommGroupScheme (Spec (CommRingCat.of R))}
    (hU : IsSplitTorus U.toGrp) (hT : IsSplitTorus T.toGrp)
    {f f' : U ⟶ T} (h : (βκ).map f = (βκ).map f') : f = f' := by
  apply hU.hom_ext_of_cocharacters
  intro ν
  apply (hT.cocharacterLattice_baseChange_bijective bκ T).injective
  rw [cocharacterLattice.baseChange_comp, cocharacterLattice.baseChange_comp, h]

omit [IsAffineHom H.X.hom] in
set_option maxHeartbeats 1500000 in
/-- The residue quotient detects containment in the lifted split torus when
all quotient-root pairings of the proposed split source vanish. -/
theorem CentralTorusModelData.exists_factor_of_zero_pairing
    {D : RelativeComponentModelData R K H} {a : D.neutral.ActionLift θ}
    (L : CentralTorusModelData D a)
    {Tₖ : CommGroupScheme (Spec (CommRingCat.of K))} {j : Tₖ.toGrp ⟶ H}
    (T : IntegralTorusData D Tₖ j) (hT : T.IsClosedSplit)
    (m : L.torus ⟶ T.torus) (hm : CommGroupScheme.groupHom m ≫ T.inclusion = L.inclusion)
    {U : CommGroupScheme (Spec (CommRingCat.of R))}
    (hU : IsSplitTorus U.toGrp) (f : U ⟶ T.torus)
    (hpair : ∀ ν : cocharacterLattice ((βκ).obj U),
      ∀ χ ∈ relativeRoots (T.specialFibreInclusion ≫ L.quotient.projection),
        latticePairing T.specialFibre χ (ν ≫ (βκ).map f) = 0) :
    ∃ l : U ⟶ L.torus, l ≫ m = f := by
  let q := T.specialFibreInclusion ≫ L.quotient.projection
  let : Smooth L.quotient.quotient.X.hom := L.quotient_reductive.2.2.smooth
  let : ConnectedSpace L.quotient.quotient.X.left := L.quotient_reductive.2.2.connectedSpace
  let : IsAffineHom L.quotient.quotient.X.hom := L.quotient_reductive.2.2.isAffineHom
  have hUκ := hU.baseChange bκ
  have hTκ : IsSplitTorus T.specialFibre.toGrp := hT.1.baseChange bκ
  have hc : IsCentral (CommGroupScheme.groupHom ((βκ).map f) ≫ q) := by
    apply isCentral_of_forall_cocharacter hUκ
    intro ν
    change IsCentral ((CommGroupScheme.groupHom (ν ≫ (βκ).map f)) ≫ T.specialFibreInclusion ≫
      L.quotient.projection)
    exact rootAnnihilatorCentrality κ L.quotient.quotient T.specialFibre hTκ q _
      (hpair ν)
  obtain ⟨l₀, hl₀⟩ := L.residue_factor ((βκ).obj U) _ hUκ hc
  obtain ⟨l, hl⟩ := hU.hom_fieldBaseChange_surjective bκ L.split (Additive.ofMul l₀)
  replace hl : (βκ).map l = Additive.ofMul l₀ := hl
  refine ⟨l, splitTorus_hom_eq_of_residue_eq hU hT.1 ?_⟩
  have hq := T.isClosedSubgroup_quotientTorus L.quotient hT L.quotient_reductive
  let : Mono q.hom.hom := hq.mono_overHom
  have hmκ : CommGroupScheme.groupHom ((βκ).map m) ≫ q =
      (γκ).map L.inclusion ≫ L.quotient.projection := by
    change (γκ).map (CommGroupScheme.groupHom m) ≫
      (γκ).map T.inclusion ≫ L.quotient.projection = _
    rw [← Category.assoc, ← Functor.map_comp, hm]
  have he : CommGroupScheme.groupHom ((βκ).map (l ≫ m)) ≫ q =
      CommGroupScheme.groupHom ((βκ).map f) ≫ q := by
    rw [Functor.map_comp, hl]
    change (l₀ ≫ CommGroupScheme.groupHom ((βκ).map m)) ≫ q = _
    rwa [Category.assoc, hmκ]
  apply congrArg Additive.ofMul
  apply Grp.hom_ext
  apply (cancel_mono q.hom.hom).mp
  exact congrArg (fun r => r.hom.hom) he

omit [IsAffineHom H.X.hom] in
private theorem genericTorusMap_of_factor
    {D : RelativeComponentModelData R K H}
    {U T : CommGroupScheme (Spec (CommRingCat.of R))}
    (m : U ⟶ T) (j : T.toGrp ⟶ D.neutral.group) :
    CommGroupScheme.groupHom ((βK).map m) ≫ D.neutral.genericTorusMap T j =
      D.neutral.genericTorusMap U (CommGroupScheme.groupHom m ≫ j) := by
  change (γK).map (CommGroupScheme.groupHom m) ≫ (γK).map j ≫ D.neutral.genericIso.hom =
    (γK).map (CommGroupScheme.groupHom m ≫ j) ≫ D.neutral.genericIso.hom
  rw [Functor.map_comp, Category.assoc]

set_option maxHeartbeats 2500000 in
/-- A fixed facet in a common apartment transports the original torus by
ambient conjugation to a pointwise-fixed torus whose units fix the specified
point. The conjugated torus lies in the equivariant central torus model. -/
theorem exists_conjugate_fixedTorus_of_fixedTorusFacetData [Finite Θ]
    (hρ : IsThetaBuildingAction F θ B ρ) (hn : ¬ ringChar 𝓀[F] ∣ Nat.card Θ)
    (i : S.toGrp ⟶ H) (hS : IsSplitTorus S.toGrp) (hi : ∀ t, i ≫ (θ t).asIso.hom = i)
    (y : B.ReducedBuilding) (P : FixedTorusFacetData B ρ i y) :
    ∃ g : rationalPoints H,
      (∀ t, (i ≫ (H.innerIso g).hom) ≫ (θ t).asIso.hom = i ≫ (H.innerIso g).hom) ∧
      ∀ s ∈ characterValuationKernel (valuation F) S.toGrp,
        rationalPoints.map (i ≫ (H.innerIso g).hom) s • y = y := by
  let : IsDiscreteValuationRing R := fixedFieldIntegersIsDVR_of_valuesFromBase F
    (fixedFieldValuesFromBase F)
  let : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
  let : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).1
  have hstable (t : Θ) : Set.MapsTo (ρ t) (B.translatedApartmentMap P.translate '' P.subset)
      (B.translatedApartmentMap P.translate '' P.subset) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [show ρ t (B.translatedApartmentMap P.translate x) =
      B.translatedApartmentMap P.translate x from P.fixed x hx t]
    exact ⟨x, hx, rfl⟩
  obtain ⟨D, hD, _, ⟨a⟩⟩ := exists_thetaStableParahoricModel hρ P.translate P.subset
    ⟨P.origin, P.origin_mem⟩ P.bounded hstable
  obtain ⟨L⟩ := nonempty_centralTorusModelData hn D a
  have hfix : D.neutral.integralPoints ≤
      B.pointwiseFixer (B.translatedApartmentMap P.translate '' P.subset) := by
    intro z hz
    rw [← D.neutralPoints_eq] at hz
    have hz' := D.neutralPoints_le_full hz
    rw [hD] at hz'
    exact hz'.2
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : ConnectedSpace D.neutral.specialFibre.X.left :=
    D.neutral.hasConnectedSpecialFibre_of_hasConnectedFibres D.neutral_connectedFibres
  let A := HenselianTorusLifting.containingMaximalData
    (k := κ) IsLocalRing.residue_surjective L.inclusion L.split L.closed
  have hA := A.relativeTorus.isSplitTorus_of_isSepClosed R
  let j := B.i ≫ (H.innerIso P.translate).hom
  have hj : IsMaximalSplitTorus j := B.isMaximalSplitTorus.comp_iso (H.innerIso P.translate)
  have hjb : (characterValuationKernel (valuation F) B.S.toGrp).map
      (rationalPoints.map j) ≤ D.full.integralPoints := by
    rw [hD]
    exact map_translatedApartmentTorus_kernel_le_oneFixer B P.translate _
      (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
  obtain ⟨U, u, eU, hU, huc, hue⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_bounded
      D.full (valuation F) (SpecialTorusIntegralModel.valuation_units_eq_one F)
      j hj.1.1 hj.1.2 hjb
  let U₀ : IntegralSplitTorusData D.full j := ⟨U, hU, u, eU, hue⟩
  have hunit := (U₀.factorNeutral D).map_characterValuationKernel_le_integralPoints
    (valuation_le_one_iff_mem_range (F := F)) (U₀.factorNeutral_isClosedSubgroup D huc)
  have : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap R κ)).obj D.neutral.group).X.left := by
    change ConnectedSpace D.neutral.specialFibre.X.left
    infer_instance
  obtain ⟨_, g, hg, e, he⟩ :=
    D.neutral.exists_integralPoint_conjugacy_of_bounded_residueMaximal
      (valuation F) (SpecialTorusIntegralModel.valuation_units_eq_one F)
      A.inclusion B.isConnectedReductive hj hunit hA A.residueMaximal
  let g' := g * P.translate
  let j' := B.i ≫ (H.innerIso g').hom
  let Tgen := D.neutral.genericTorusMap A.torus A.inclusion
  have he' : j' = CommGroupScheme.groupHom e.hom ≫ Tgen := by
    show B.i ≫ (H.innerIso (g * P.translate)).hom = _
    rw [innerIso_mul_hom, ← Category.assoc]
    exact he
  have hmoved (x : B.Apartment) (hx : x ∈ P.subset) :
      g' • B.apartmentMap x = P.translate • B.apartmentMap x := by
    show (g * P.translate) • _ = _
    rw [mul_smul]
    exact B.apartment.mem_pointwiseFixer.mp (hfix hg) _ ⟨x, hx, rfl⟩
  have hfix' : D.neutral.integralPoints ≤
      B.pointwiseFixer (B.translatedApartmentMap g' '' P.subset) := by
    have himg : B.translatedApartmentMap g' '' P.subset =
        B.translatedApartmentMap P.translate '' P.subset :=
      Set.image_congr (fun x hx => hmoved x hx)
    rw [himg]
    exact hfix
  let T : IntegralTorusData D B.S j' :=
    { torus := A.torus
      inclusion := A.inclusion
      genericIso :=
        { hom := CommGroupScheme.groupHom e.inv
          inv := CommGroupScheme.groupHom e.hom
          hom_inv_id := congrArg CommGroupScheme.groupHom e.inv_hom_id
          inv_hom_id := congrArg CommGroupScheme.groupHom e.hom_inv_id }
      generic_comm := by
        change Tgen = CommGroupScheme.groupHom e.inv ≫ j'
        rw [he', ← Category.assoc]
        change Tgen = CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ Tgen
        rw [Iso.inv_hom_id]
        exact (Category.id_comp Tgen).symm }
  have hT : T.IsClosedSplit := ⟨hA, A.closed⟩
  have hpairs (ν : cocharacterLattice S) {χ : characterLattice T.specialFibre}
      (hχ : χ ∈ relativeRoots (T.specialFibreInclusion ≫ L.quotient.projection)) :
      latticePairing T.specialFibre χ (T.cocharacterSpecialization hT.1 (ν ≫ P.torusHom)) = 0 := by
    obtain ⟨ε, hε, _, hx⟩ := P.cocharacter_step ν
    exact latticePairing_specialization_eq_zero_of_step B g' hfix' T hT.1
      L.quotient L.quotient_reductive P.origin_mem hε hx hχ
  let m : L.torus ⟶ T.torus := Additive.ofMul A.subtorusHom
  have hm : CommGroupScheme.groupHom m ≫ T.inclusion = L.inclusion := A.contains
  obtain ⟨I, hI, ⟨eS⟩⟩ := id hS
  let : Finite I := hI
  let : Fintype I := Fintype.ofFinite I
  let SR := splitTorus.commGroupScheme (Spec (CommRingCat.of R)) I
  have hSR : IsSplitTorus SR.toGrp := isSplitTorus_splitTorus I
  let eSK : (βK).obj SR ≅ S :=
    splitTorus.commBaseChangeIso bK I ≪≫ (CommGroupScheme.isoOfGroupIso eS).symm
  obtain ⟨fR, hfR⟩ := hSR.hom_fieldBaseChange_surjective bK hT.1
    (eSK.hom ≫ P.torusHom ≫ e.hom)
  replace hfR : (βK).map fR = eSK.hom ≫ P.torusHom ≫ e.hom := hfR
  have hspec (ν : cocharacterLattice ((βκ).obj SR)) :
      ∃ c : cocharacterLattice S,
        T.cocharacterSpecialization hT.1 (c ≫ P.torusHom) = ν ≫ (βκ).map fR := by
    obtain ⟨νR, rfl⟩ := (hSR.cocharacterLattice_baseChange_bijective bκ SR).surjective ν
    let c := cocharacterLattice.baseChange bK SR νR ≫ eSK.hom
    refine ⟨c, ?_⟩
    have hgen : T.genericCocharacterEquiv hT.1 (νR ≫ fR) = c ≫ P.torusHom := by
      change cocharacterLattice.baseChange bK T.torus (νR ≫ fR) ≫ e.inv =
        (cocharacterLattice.baseChange bK SR νR ≫ eSK.hom) ≫ P.torusHom
      rw [cocharacterLattice.baseChange_comp, hfR]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hgen, IntegralTorusData.cocharacterSpecialization, AddEquiv.trans_apply,
      AddEquiv.symm_apply_apply]
    exact cocharacterLattice.baseChange_comp bκ νR fR
  obtain ⟨lR, hlR⟩ := L.exists_factor_of_zero_pairing T hT m hm hSR fR
    (fun ν χ hχ => by
      obtain ⟨c, hc⟩ := hspec ν
      rw [← hc]
      exact hpairs c hχ)
  let lift : S ⟶ (βK).obj L.torus := eSK.inv ≫ (βK).map lR
  let Lgen := D.neutral.genericTorusMap L.torus L.inclusion
  let i' := CommGroupScheme.groupHom P.torusHom ≫ j'
  have hlift : CommGroupScheme.groupHom lift ≫ Lgen = i' := by
    have hmK : lift ≫ (βK).map m = P.torusHom ≫ e.hom := by
      show (eSK.inv ≫ (βK).map lR) ≫ (βK).map m = _
      rw [Category.assoc, ← Functor.map_comp, hlR, hfR, Iso.inv_hom_id_assoc]
    calc
      CommGroupScheme.groupHom lift ≫ Lgen =
          CommGroupScheme.groupHom (lift ≫ (βK).map m) ≫ Tgen := by
        change CommGroupScheme.groupHom lift ≫ Lgen =
          (CommGroupScheme.groupHom lift ≫ CommGroupScheme.groupHom ((βK).map m)) ≫ Tgen
        rw [Category.assoc, genericTorusMap_of_factor m T.inclusion, hm]
      _ = i' := by
        rw [hmK]
        change (CommGroupScheme.groupHom P.torusHom ≫ CommGroupScheme.groupHom e.hom) ≫ Tgen =
          CommGroupScheme.groupHom P.torusHom ≫ j'
        rw [Category.assoc]
        exact congrArg (CommGroupScheme.groupHom P.torusHom ≫ ·) he'.symm
  have hgenact (t : Θ) : (γK).map (L.action t).asIso.hom ≫ Lgen =
      Lgen ≫ (θ t).asIso.hom := by
    change (γK).map (L.action t).asIso.hom ≫ (γK).map L.inclusion ≫ D.neutral.genericIso.hom =
      ((γK).map L.inclusion ≫ D.neutral.genericIso.hom) ≫ (θ t).asIso.hom
    rw [← Category.assoc, ← Functor.map_comp, L.equivariant t, Functor.map_comp,
      Category.assoc, a.generic_comm, Category.assoc]
  let q := g * P.conjugator
  have hconj : i ≫ (H.innerIso q).hom = i' := by
    show i ≫ (H.innerIso (g * P.conjugator)).hom =
      CommGroupScheme.groupHom P.torusHom ≫ B.i ≫ (H.innerIso (g * P.translate)).hom
    rw [innerIso_mul_hom, ← Category.assoc, P.torus_comm, innerIso_mul_hom]
    simp only [Category.assoc]
  refine ⟨q, ?_, ?_⟩
  · intro t
    let α : (βK).obj L.torus ⟶ (βK).obj L.torus :=
      Additive.ofMul ((γK).map (L.action t).asIso.hom)
    let f' := lift ≫ α ≫ (βK).map m ≫ e.inv
    have hf' : CommGroupScheme.groupHom f' ≫ j' = i' ≫ (θ t).asIso.hom := by
      rw [he']
      change (CommGroupScheme.groupHom lift ≫ CommGroupScheme.groupHom α ≫
        CommGroupScheme.groupHom ((βK).map m) ≫ CommGroupScheme.groupHom e.inv) ≫
          CommGroupScheme.groupHom e.hom ≫ Tgen = _
      simp only [Category.assoc]
      change CommGroupScheme.groupHom lift ≫ CommGroupScheme.groupHom α ≫
        CommGroupScheme.groupHom ((βK).map m) ≫ CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫
          Tgen = _
      rw [Iso.inv_hom_id]
      change CommGroupScheme.groupHom lift ≫ CommGroupScheme.groupHom α ≫
        CommGroupScheme.groupHom ((βK).map m) ≫ 𝟙 _ ≫ Tgen = _
      rw [Category.id_comp, genericTorusMap_of_factor m T.inclusion, hm]
      change CommGroupScheme.groupHom lift ≫ (γK).map (L.action t).asIso.hom ≫ Lgen = _
      rw [hgenact t, ← Category.assoc, hlift]
    have heq : f' = P.torusHom :=
      hρ.torusHom_eq_of_fixed_steps t g' P.torusHom f' hS i q (hi t) hconj hf' P.origin
        (by rw [hmoved P.origin P.origin_mem]; exact P.fixed _ P.origin_mem t)
        (fun ν => by
          obtain ⟨ε, hε, hε', hx⟩ := P.cocharacter_step ν
          refine ⟨ε, hε, hε', ?_⟩
          rw [hmoved _ hx]
          exact P.fixed _ hx t)
    rw [hconj, ← hf', heq]
  · intro s hs
    have hs' : rationalPoints.map (CommGroupScheme.groupHom lift) s ∈
        characterValuationKernel (valuation F) ((βK).obj L.torus).toGrp :=
      IntegerValuation.map_mem_characterValuationKernel (valuation F) _ hs
    have hsint := D.neutral.map_genericHom_mem_integralPoints_of_split_characterKernel
      (valuation_le_one_iff_mem_range (F := F)) L.split L.inclusion L.closed _ hs'
    change rationalPoints.map Lgen (rationalPoints.map (CommGroupScheme.groupHom lift) s) ∈
      D.neutral.integralPoints at hsint
    rw [← rationalPoints.map_comp_apply, hlift, ← hconj] at hsint
    exact B.apartment.mem_pointwiseFixer.mp (hfix hsint) y ⟨P.target, P.target_mem, P.target_eq⟩

end Langlands.Geometry.Building.MaximalUnramified
