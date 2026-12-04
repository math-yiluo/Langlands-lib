import Langlands.Geometry.Building.UnramifiedUnitFixedSplitApartment
import Langlands.Geometry.Building.TameDescent.FixedApartmentLinear
import Langlands.Geometry.Building.TameDescent.FiniteGroupChartAction
import Langlands.Geometry.Building.TameDescent.ChartCocharacterAction
import Langlands.Geometry.Building.TameDescent.InvariantNeutralModel
import Langlands.Geometry.Building.TameDescent.InvariantReductiveQuotient
import Langlands.Geometry.Building.TameDescent.FixedResidueSplitRank
import Langlands.Geometry.Building.TameDescent.QuotientRootDisplacement
import Langlands.Geometry.Building.TameDescent.IntegralTorusDirectionSpecialization
import Langlands.Geometry.Building.TameDescent.IntegralTorusCompensation
import Langlands.Geometry.Building.TameDescent.FixedCentralDirections
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.Rational.SplitRankMaximality

/-! # The displacement between two fixed points in an apartment carrying a fixed torus -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F
local notation "κ" => IsLocalRing.ResidueField R
local notation "bκ" => IntegralModel.residueBaseMap R
local notation "bK" => Spec.algebraMap R K

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
variable [IsAffineHom H.X.hom]

private local instance : IsDiscreteValuationRing R :=
  fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
private local instance : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
private local instance : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).1
private local instance : Infinite κ := SpecialTorusIntegralModel.infinite_residueField_fixedFieldIntegers F

private theorem nat_card_isUnit {Θ : Type u} [Finite Θ]
    (ht : ¬ ringChar 𝓀[F] ∣ Nat.card Θ) : IsUnit (Nat.card Θ : R) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast]
  intro hzero
  apply ht
  rw [← CharP.cast_eq_zero_iff (𝓀[F]) (ringChar 𝓀[F])]
  apply (residueToFixedField F).injective
  rw [map_natCast, map_zero, hzero]

omit [IsAffineHom H.X.hom] in
private theorem exists_neutralIntegralTorus
    (D : RelativeComponentModelData R K H)
    {S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    (i : S.toGrp ⟶ H) (hi : IsSplitSubtorus i)
    (hbound : (characterValuationKernel (valuation F) S.toGrp).map
      (rationalPoints.map i) ≤ D.full.integralPoints) :
    ∃ T : IntegralTorusData D S i, T.IsClosedSplit := by
  obtain ⟨T, t, e, hT, ht, he⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_bounded
      D.full (valuation F) (SpecialTorusIntegralModel.valuation_units_eq_one F) i hi.1 hi.2 hbound
  let : GeometricallyConnected T.toGrp.X.hom := hT.isReductive.geometricallyConnected
  let t' := RelativeIdentityComponent.factor t D.isRelativeComponent
  have hcomp : t' ≫ D.inclusion.hom = t := RelativeIdentityComponent.factor_comp t D.isRelativeComponent
  let e' : ((GroupScheme.baseChange bK).obj T.toGrp) ≅ S.toGrp :=
    { hom := CommGroupScheme.groupHom e.hom
      inv := CommGroupScheme.groupHom e.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom e.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom e.inv_hom_id }
  refine ⟨⟨T, e', t', ?_⟩, hT, D.isRelativeComponent.isClosedSubgroup_of_comp (hcomp ▸ ht)⟩
  change D.neutral.genericTorusMap T t' = CommGroupScheme.groupHom e.hom ≫ i
  rw [← he]
  unfold IntegralModel.genericTorusMap
  have hs := D.inclusion.generic_comm
  rw [Category.comp_id] at hs
  rw [← hs, ← Category.assoc, ← CategoryTheory.Functor.map_comp, hcomp]

private theorem mkQ_compensatedCocharacter
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H} {B : BuildingData F H}
    {ρ : Θ →* Equiv.Perm B.ReducedBuilding} (hρ : IsThetaBuildingAction F θ B ρ)
    (t : Θ) (g p : rationalPoints H) {a b : B.Apartment}
    (ha : ρ t (B.translatedApartmentMap g a) = B.translatedApartmentMap g a)
    (hb : ρ t (B.translatedApartmentMap g b) = B.translatedApartmentMap g b)
    (hpa : p • B.translatedApartmentMap g a = B.translatedApartmentMap g a)
    (hpb : p • B.translatedApartmentMap g b = B.translatedApartmentMap g b)
    (f : B.S ≅ B.S)
    (hf : (B.i ≫ (H.innerIso g).hom) ≫ (θ t).asIso.hom ≫ (H.innerIso p).hom =
      CommGroupScheme.groupHom f.hom ≫ B.i ≫ (H.innerIso g).hom)
    (w : V B.S) (hw : (Submodule.Quotient.mk w : TranslationSpace B.i) = b -ᵥ a) :
    (Submodule.Quotient.mk (cocharacterMapReal f.hom w) : TranslationSpace B.i) = b -ᵥ a := by
  obtain ⟨c, e, he⟩ := hρ t
  let gam := (θ t).asIso ≪≫ H.innerIso p
  let Φ : Equiv.Perm B.ReducedBuilding := (ρ t).trans (MulAction.toPerm p)
  have hmap : ((MulAut.conj p).toMonoidHom.comp (rationalPoints.map (θ t).asIso.hom)) =
      rationalPoints.map gam.hom := by
    refine MonoidHom.ext fun z => ?_
    change (MulAut.conj p) (rationalPoints.map (θ t).asIso.hom z) =
      rationalPoints.map ((θ t).asIso.hom ≫ (H.innerIso p).hom) z
    rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    rfl
  have hchart := he.trans (KPApartmentData.IsChartIso.smul B.apartment p)
  rw [hmap] at hchart
  have hΦa : Φ (B.translatedApartmentMap g a) = B.translatedApartmentMap g a :=
    (congrArg (p • ·) ha).trans hpa
  have hΦb : Φ (B.translatedApartmentMap g b) = B.translatedApartmentMap g b :=
    (congrArg (p • ·) hb).trans hpb
  obtain ⟨π, hπ⟩ := exists_order_eq_one F
  have hi : CommGroupScheme.groupHom (𝟙 B.S) ≫ B.i ≫ (H.innerIso g).hom =
      B.i ≫ (H.innerIso g).hom := by change 𝟙 B.S.toGrp ≫ _ = _; simp
  have hfk : CommGroupScheme.groupHom f.hom ≫ B.i ≫ (H.innerIso g).hom =
      (B.i ≫ (H.innerIso g).hom) ≫ gam.hom := by simpa only [gam, Iso.trans_hom, Category.assoc] using hf.symm
  have hid (v : V B.S) : cocharacterMapReal (𝟙 B.S) v = v := by
    induction v using TensorProduct.inductionOn with
    | tmul r q => rw [cocharacterMapReal_tmul, Category.comp_id]
    | add x y hx hy => rw [map_add, hx, hy]
  have h := B.chartCocharacterAction gam _ _ Φ hchart B.S (B.i ≫ (H.innerIso g).hom)
    g g (𝟙 B.S) f.hom hi hfk π hπ a a hΦa w
  rw [hid w, hw, vsub_vadd, hΦb] at h
  change g • B.apartmentMap b = g • B.apartmentMap _ at h
  have hc := B.apartmentMap_injective (MulAction.injective g h)
  rw [hc, vadd_vsub]

/-- In a translated chart carrying the maximal split torus of the generic
fixed identity component, the displacement between two fixed points lies
in the reduced cocharacter image of that torus. -/
def ThetaFixedDisplacementStatement : Prop :=
  ∀ (Θ : Type u) [Group Θ] [Finite Θ], ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (C : GroupScheme (Spec (CommRingCat.of K))) (c : C ⟶ H),
      IsFixedPointRepresentation θ c →
      ∀ (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
        (j : G ⟶ C), IsOpenImmersion j.hom.hom.left → IsConnectedReductive G →
        ∀ (B : BuildingData F H) (B₀ : BuildingData F G) (ρ : Θ →* Equiv.Perm B.ReducedBuilding),
          IsThetaBuildingAction F θ B ρ →
          ∀ (g : rationalPoints H) (f : B₀.S ⟶ B.S),
            CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = B₀.i ≫ j ≫ c →
            ∀ a b : B.Apartment,
              (∀ t, ρ t (B.translatedApartmentMap g a) = B.translatedApartmentMap g a) →
              (∀ t, ρ t (B.translatedApartmentMap g b) = B.translatedApartmentMap g b) →
              ∃ u : V B₀.S,
                (Submodule.Quotient.mk (cocharacterMapReal f u) : TranslationSpace B.i) = b -ᵥ a

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4200000 in
/-- The neutral pair fixer controls the displacement through the center of
its reductive residue quotient. Integral conjugacy computes the action on
these directions, and the rank bound and averaging identify the fixed image. -/
theorem thetaFixedDisplacement : ThetaFixedDisplacementStatement (F := F) (H := H) := by
  intro Θ _ _ hΘ θ C c hc G _ j hj hG B B₀ ρ hρ g f hf a b ha hb
  let : Fintype Θ := Fintype.ofFinite Θ
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : Mono (j ≫ c).hom.hom := hc.mono_open_comp hj
  let X := B.translatedApartmentMap g '' ({a,b} : Set B.Apartment)
  obtain ⟨D, hD⟩ := exists_relativeComponentModelData_of_vertexInputs
    vertexOneStabilizerMaximalBounded finiteVertexFixerApproximation maximalBoundedIntegralModel
    IntegralModel.smoothIntersection IntegralModel.finiteIndexEnlargement F H B g {a,b}
    ⟨a, Set.mem_insert _ _⟩ (fun l => ((Set.toFinite {a,b}).image l).bddAbove)
  change D.full.integralPoints = characterValuationKernel (valuation F) H ⊓ B.pointwiseFixer X at hD
  have hfix (t : Θ) (x : B.ReducedBuilding) (hx : x ∈ X) : ρ t x = x := by
    obtain ⟨y, hy, rfl⟩ := hx
    rcases Set.mem_insert_iff.mp hy with e | e
    · rw [e]; exact ha t
    · rw [Set.mem_singleton_iff.mp e]; exact hb t
  have hfixer : D.neutral.integralPoints ≤ B.pointwiseFixer X := by
    intro p hp
    have hp' := D.neutralPoints_le_full (D.neutralPoints_eq ▸ hp)
    rw [hD] at hp'
    exact hp'.2
  have hStable (t : Θ) (p : rationalPoints H) (hp : p ∈ D.full.integralPoints) :
      rationalPoints.map (θ t).asIso.hom p ∈ D.full.integralPoints := by
    rw [hD] at hp ⊢
    refine ⟨IntegerValuation.map_mem_characterValuationKernel (valuation F) _ hp.1, ?_⟩
    apply B.apartment.mem_pointwiseFixer.mpr
    intro x hx
    have hn := B.apartment.mem_pointwiseFixer.mp hp.2 x hx
    rw [← hfix t x hx, ← hρ.map_smul, hn]
  obtain ⟨θN, hθN⟩ := IntegralModel.invariantNeutralModel D θ
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F) hStable
  let s := B₀.i ≫ j ≫ c
  let i := B.i ≫ (H.innerIso g).hom
  have hi := B.isMaximalSplitTorus.comp_iso (H.innerIso g)
  have hs : IsSplitSubtorus s :=
    isSplitSubtorus_comp_mono B.isConnectedReductive (j ≫ c) B₀.isMaximalSplitTorus.1
  have htorusBound {U : CommGroupScheme (Spec (CommRingCat.of K))}
      (q : U.toGrp ⟶ H) (b : U ⟶ B.S) (hq : CommGroupScheme.groupHom b ≫ i = q) :
      (characterValuationKernel (valuation F) U.toGrp).map (rationalPoints.map q) ≤
        D.full.integralPoints := by
    rw [hD]
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨IntegerValuation.map_mem_characterValuationKernel (valuation F) _ hr, ?_⟩
    apply B.apartment.mem_pointwiseFixer.mpr
    rintro _ ⟨x, _, rfl⟩
    exact unit_smul_translatedApartmentMap B hq hr x
  obtain ⟨T, hT⟩ := exists_neutralIntegralTorus D i hi.1 (htorusBound i (𝟙 B.S) (by
    change 𝟙 B.S.toGrp ≫ i = i
    rw [Category.id_comp]))
  obtain ⟨A, hA⟩ := exists_neutralIntegralTorus D s hs (htorusBound s f hf)
  obtain ⟨r, hr, hrK⟩ := A.exists_integralFactor T hA.1 hT.1 f hf
  obtain ⟨Q, hQ⟩ := SpecialFibreQuotientData.exists_isReductiveQuotient D
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : Smooth D.neutral.specialFibre.X.hom := by
    change Smooth (Limits.pullback.snd D.neutral.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F)))
    infer_instance
  let : IsAffineHom D.neutral.specialFibre.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) D.neutral.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F)) D.neutral.affine
  let : Smooth Q.quotient.X.hom := hQ.2.2.smooth
  let : Smooth Q.radical.X.hom := hQ.1.smooth
  let : ConnectedSpace Q.radical.X.left := hQ.1.connectedSpace
  let : IsClosedImmersion Q.radicalInclusion.hom.hom.left := hQ.1.isClosedSubgroup
  let : IsAffineHom Q.radical.X.hom := hQ.1.isClosedSubgroup.isAffineHom
  let : QuasiCompact (Q.projection.hom.hom.left ≫ Q.quotient.X.hom) := by rw [Over.w]; infer_instance
  let : QuasiCompact Q.projection.hom.hom.left := QuasiCompact.of_comp _ Q.quotient.X.hom
  let θκ := ((GroupScheme.baseChange bκ).mapAut D.neutral.group).comp θN
  obtain ⟨θQ, hθQ⟩ := invariantReductiveQuotient κ _ _ _ Q.radicalInclusion hQ.1
    Q.projection hQ.2.1 Θ θκ
  obtain ⟨U, q, hq, hqcl⟩ := exists_isFixedPointRepresentation θQ
  let : IsClosedImmersion q.hom.hom.left := hqcl
  let : IsAffineHom U.X.hom := by rw [← Over.w q.hom.hom]; infer_instance
  have hUrank : splitRank U ≤ splitRank G :=
    fixedResidueSplitRank (θ := θ) c hc j hj hG (nat_card_isUnit hΘ)
      D.neutral D.neutral_smooth θN hθN Q.quotient θQ Q.projection
      (Q.projection_smooth hQ) (SpecialFibreQuotientData.hasSmoothConnectedUnipotentKernel hQ).2.2
      (fun t => (hθQ t).symm) U q hq
  let aQ := A.specialFibreInclusion ≫ Q.projection
  have haQ : IsSplitSubtorus aQ :=
    (show IsSplitSubtorus A.specialFibreInclusion from
      ⟨hA.1.baseChange bκ, hA.2.baseChange bκ⟩).comp_of_unipotent_kernel
      Q.radicalInclusion hQ.1.isUnipotent Q.projection hQ.2.1.2.2.2.le
  have hsθ (t : Θ) : s ≫ (θ t).asIso.hom = s := by
    simpa only [s, Category.assoc] using hc.comp_fixed (B₀.i ≫ j) t
  have hAθ (t : Θ) : A.inclusion ≫ (θN t).asIso.hom = A.inclusion := by
    let : Smooth A.torus.toGrp.X.hom := hA.1.smooth
    apply Grp.hom_ext
    apply Langlands.AbelianScheme.genericFibre_map_injective K
    have h : (GroupScheme.baseChange bK).map (A.inclusion ≫ (θN t).asIso.hom) =
        (GroupScheme.baseChange bK).map A.inclusion := by
      apply (cancel_mono D.neutral.genericIso.hom).mp
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hθN t, ← Category.assoc, A.generic_comm,
        Category.assoc, hsθ]
    exact congrArg (fun p => p.hom.hom) h
  have haQθ (t : Θ) : aQ ≫ (θQ t).asIso.hom = aQ := by
    change (A.specialFibreInclusion ≫ Q.projection) ≫ (θQ t).asIso.hom = _
    rw [Category.assoc, hθQ t, ← Category.assoc]
    change ((GroupScheme.baseChange bκ).map A.inclusion ≫
      (GroupScheme.baseChange bκ).map (θN t).asIso.hom) ≫ Q.projection = _
    rw [← CategoryTheory.Functor.map_comp, hAθ]
    rfl
  have haQle : SubgroupFunctor.range aQ ≤ SubgroupFunctor.range q := by
    intro Y x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply SubgroupFunctor.mem_range.mpr
    apply (hq.2 _ _).mpr
    intro t
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun p => y ≫ p.hom.hom) (haQθ t)
  let qRep : (SubgroupFunctor.range q).IsRepresentedBy q := ⟨hq.1, rfl⟩
  let aU := qRep.factorHom aQ haQle
  have haU : aU ≫ q = aQ := qRep.factorHom_comp aQ haQle
  have haUSplit : IsSplitSubtorus aU :=
    ⟨haQ.1, IsClosedSubgroup.of_comp hqcl (haU.symm ▸ haQ.2)⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := hA.1
  let : Finite I := hI
  let eK := A.genericIso.symm ≪≫ (GroupScheme.baseChange bK).mapIso e ≪≫ splitTorus.baseChangeIso bK I
  let eκ := (GroupScheme.baseChange bκ).mapIso e ≪≫ splitTorus.baseChangeIso bκ I
  have hRank : (Nat.card I : ℕ∞) = splitRank G :=
    B₀.isMaximalSplitTorus.card_eq_splitRank_of_extension
      (fun J _ m hm => exists_maximalSplitTorus_extension G
        (T := splitTorus.commGroupScheme (Spec (CommRingCat.of K)) J) m ⟨isSplitTorus_splitTorus J, hm⟩)
      (fun T₀ t₀ ht₀ => by
        obtain ⟨_, e₀, _⟩ := smoothMaximalSplitTorusConjugacy K G B₀.S T₀ B₀.i t₀
          B₀.isMaximalSplitTorus ht₀
        exact ⟨e₀.symm⟩) I eK
  have haUMax : IsMaximalSplitTorus aU :=
    haUSplit.isMaximalSplitTorus_of_splitRank_le I eκ (hUrank.trans hRank.ge)
  have hTmax : IsMaximalTorus T.specialFibreInclusion := by
    apply IntegralModel.isMaximalTorus_specialFibre_of_generic B.isConnectedReductive D.neutral hT.1 hT.2
    exact T.genericHom_isMaximalSplitTorus hi
  let tQ := T.specialFibreInclusion ≫ Q.projection
  have htQMax : IsMaximalSplitTorus tQ :=
    (IsMaximalSplitTorus.comp_iff_of_perfect_field_unipotent_kernel
      Q.radicalInclusion hQ.1.isClosedSubgroup hQ.1.isUnipotent
      Q.projection hQ.2.1 T.specialFibreInclusion).mpr
      (hTmax.isMaximalSplitTorus (hT.1.baseChange bκ))
  obtain ⟨w, hw⟩ := (rootAnnihilator B.i).mkQ_surjective (b -ᵥ a)
  let E := T.realCocharacterSpecialization hT.1
  let L : V T.specialFibre →ₗ[ℝ] TranslationSpace B.i :=
    (rootAnnihilator B.i).mkQ.comp E.symm.toLinearMap
  have hwC : E w ∈ rootAnnihilator tQ := by
    apply mem_rootAnnihilator.mpr
    intro χ hχ
    have h := T.eval_realCocharacterSpecialization hT.1 ((T.characterSpecialization hT.1).symm χ) w
    rw [AddEquiv.apply_symm_apply] at h
    rw [show eval T.specialFibre χ (E w) = _ from h]
    exact quotientRootDisplacement B D g a b hfixer T hT Q hQ w hw χ hχ
  obtain ⟨⟨Z, z, hz⟩, -⟩ := splitComponentStatement κ Q.quotient hQ.2.2
  obtain ⟨bZ, hbZ, -, -, hrange, -, -⟩ :=
    (relativeSplitCentralDirections κ Q.quotient hQ.2.2 T.specialFibre tQ htQMax).2.2.2.2.2.2
      Z z hz
  obtain ⟨wZ, hwZ⟩ : E w ∈ (cocharacterMapReal bZ).range := by rw [hrange]; exact hwC
  obtain ⟨τ, hτ⟩ := exists_splitComponentAction hz θQ
  -- Compare the residue action with a chart automorphism after conjugation
  -- by an integral point of the pair fixer.
  have hInvariant (t : Θ) :
      L (cocharacterMapReal bZ (cocharacterMapReal (τ t).asIso.hom wZ)) =
        L (cocharacterMapReal bZ wZ) := by
    obtain ⟨m, e, f', he, hf', heκ⟩ := T.integralTorusCompensation
      (θN t).asIso (θ t).asIso (hθN t) hT.1 hTmax
    let p := D.neutral.integralPointMap m
    have hp : p ∈ D.neutral.integralPoints := ⟨m, rfl⟩
    have hpfix := B.apartment.mem_pointwiseFixer.mp (hfixer hp)
    have hpa := hpfix _ ⟨a, Set.mem_insert _ _, rfl⟩
    have hpb := hpfix _ ⟨b, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
    have hd := mkQ_compensatedCocharacter hρ t g p (ha t) (hb t) hpa hpb f' hf' w hw
    let r' := (CommGroupScheme.baseChange bκ).map e.hom
    let mQ := rationalPoints.map Q.projection (D.neutral.reduction m)
    have hred' : CommGroupScheme.groupHom r' ≫ tQ =
        tQ ≫ (θQ t).asIso.hom ≫ (Q.quotient.innerIso mQ).hom := by
      have h := congrArg (fun p => p ≫ Q.projection) heκ
      simp only [Category.assoc] at h
      have hinn : Q.projection ≫ (Q.quotient.innerIso mQ).hom =
          (D.neutral.specialFibre.innerIso (D.neutral.reduction m)).hom ≫ Q.projection :=
        (innerIso_hom_comp Q.projection (D.neutral.reduction m)).symm
      change CommGroupScheme.groupHom r' ≫ T.specialFibreInclusion ≫ Q.projection =
        T.specialFibreInclusion ≫ (Q.projection ≫ (θQ t).asIso.hom) ≫
          (Q.quotient.innerIso mQ).hom
      rw [hθQ t, Category.assoc, hinn]
      exact h.symm
    have hbAct : bZ ≫ r' = (τ t).asIso.hom ≫ bZ := by
      let : IsClosedImmersion tQ.hom.hom.left := htQMax.1.2
      let : Mono tQ.hom.hom := Over.mono_of_mono_left _
      apply Additive.toMul.injective
      apply Grp.hom_ext
      apply (cancel_mono tQ.hom.hom).mp
      have h :
          (CommGroupScheme.groupHom bZ ≫ CommGroupScheme.groupHom r') ≫ tQ =
            (CommGroupScheme.groupHom (τ t).asIso.hom ≫ CommGroupScheme.groupHom bZ) ≫ tQ := by
        rw [Category.assoc, hred', ← Category.assoc (CommGroupScheme.groupHom bZ), hbZ,
          ← Category.assoc, ((hz.1.2.comp_iso (θQ t).asIso).comp_innerIso_hom mQ),
          Category.assoc, hbZ, hτ]
      exact congrArg (fun p => p.hom.hom) h
    have hSpec := T.realCocharacterSpecialization_comp_apply T hT.1 hT.1 e.hom f'.hom he w
    change E (cocharacterMapReal f'.hom w) = cocharacterMapReal r' (E w) at hSpec
    rw [← ApartmentEmbedding.cocharacterMapReal_comp_apply, ← hbAct,
      ApartmentEmbedding.cocharacterMapReal_comp_apply, hwZ, ← hSpec]
    change (Submodule.Quotient.mk (E.symm (E (cocharacterMapReal f'.hom w))) :
      TranslationSpace B.i) = Submodule.Quotient.mk (E.symm (E w))
    rw [E.symm_apply_apply, E.symm_apply_apply, hd]
    exact hw.symm
  let rκ := (CommGroupScheme.baseChange bκ).map r
  have hrκ : CommGroupScheme.groupHom rκ ≫ tQ = aU ≫ q := by
    rw [haU]
    change (GroupScheme.baseChange bκ).map (CommGroupScheme.groupHom r) ≫
      (GroupScheme.baseChange bκ).map T.inclusion ≫ Q.projection =
      (GroupScheme.baseChange bκ).map A.inclusion ≫ Q.projection
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hr]
  obtain ⟨uκ, huκ⟩ := fixedCentralDirection hq hz.1.2 haUMax htQMax.1.2 hτ rκ bZ
    hrκ hbZ (TranslationSpace B.i) L wZ hInvariant
  let u := (A.realCocharacterSpecialization hA.1).symm uκ
  have hu := A.realCocharacterSpecialization_comp_apply T hA.1 hT.1 r f hrK u
  change E (cocharacterMapReal f u) =
    cocharacterMapReal rκ (A.realCocharacterSpecialization hA.1 u) at hu
  rw [LinearEquiv.apply_symm_apply] at hu
  refine ⟨u, ?_⟩
  rw [LinearMap.comp_apply, hwZ, ← hu] at huκ
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    hw] at huκ
  rw [← Submodule.mkQ_apply]
  exact huκ

end Langlands.Geometry.Building.MaximalUnramified
