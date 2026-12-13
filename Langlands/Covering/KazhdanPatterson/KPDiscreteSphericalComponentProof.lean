import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteCentralCharacter
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.TraceFormula.IsotypicTrace.OccurrenceClosure

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global NumberField _root_.Topology
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.TraceFormula.IsotypicTrace Langlands.HarmonicAnalysis

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- If a compact open subgroup moves a nonzero vector by at most half its norm,
any smooth representation whose intertwining images approximate the vector has
nonzero invariants under that subgroup. -/
theorem fixedVectors_ne_bot_of_near_invariance
    {G E W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [AddCommGroup W] [Module ℂ W]
    (R : G →* (E →L[ℂ] E)) (hn : ∀ g x, ‖R g x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => R g x)
    (L : OpenSubgroup G) (hL : IsCompact (L : Set G))
    (w : E) (hw : w ≠ 0) (hm : ∀ g ∈ L, ‖R g w - w‖ ≤ ‖w‖ / 2)
    (π : Representation ℂ G W) (hπ : IsSmooth π)
    (hd : w ∈ (⨆ T : W →ₗ[ℂ] E, ⨆ (_ : ∀ g x, T (π g x) = R g (T x)),
        LinearMap.range T).topologicalClosure) : fixedVectors π L.toSubgroup ≠ ⊥ := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let f := Hecke.TestFunction.subgroupIndicator L hL
  have hfc : Continuous (f : G → ℂ) := f.locallyConstant.continuous
  have hfi : Integrable (f : G → ℂ) μ := hfc.integrable_of_hasCompactSupport f.hasCompactSupport
  let P := Analysis.integratedIsometricAction μ R hn (fun x => (hc x).aestronglyMeasurable) f hfi
  intro hbot
  have hw0 : P w = 0 := by
    change w ∈ LinearMap.ker P.toLinearMap
    refine Submodule.topologicalClosure_minimal _ ?_ P.isClosed_ker hd
    refine iSup_le fun T => iSup_le fun hT => ?_
    rintro _ ⟨x, rfl⟩
    change (∫ g, f g • R g (T x) ∂μ) = 0
    rw [← map_integratedAction R π μ hc hπ T hT f x]
    have hx := Hecke.integratedAction_mem_fixedVectors μ π hπ
      (Hecke.TestFunction.subgroupIndicator_mem L hL) x
    rw [hbot, Submodule.mem_bot] at hx
    exact (congrArg T hx).trans (map_zero T)
  have hwL : (∫ g in (L : Set G), R g w ∂μ) = 0 := by
    rw [← integral_indicator L.isOpen.measurableSet, ← hw0]
    change _ = ∫ g, f g • R g w ∂μ
    congr 1
    funext g
    by_cases hg : g ∈ L <;> simp [f, Hecke.TestFunction.subgroupIndicator_apply, hg]
  have hlim := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun g => R g w - w)
    hL.measure_lt_top hm
  rw [integral_sub ((hc w).continuousOn.integrableOn_compact hL)
    (integrableOn_const hL.measure_lt_top.ne), hwL, zero_sub, norm_neg, setIntegral_const,
    norm_smul, Real.norm_of_nonneg measureReal_nonneg, mul_comm] at hlim
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self (norm_pos_iff.mpr hw))
    (Hecke.HeckeAlgebra.compactOpen_mass_pos μ L hL))) hlim

open scoped Classical

section Level

variable {K : Type} [Field K] [NumberField K] {n r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

variable (A : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) (rootsOfUnity n K))
  [∀ v, TopologicalSpace (A.localCocycle v).Extension]

/-- At a tame finite place the projection identifies the open lifted level
homeomorphically with the compact integral linear group. -/
theorem isCompact_kpLiftedLevel (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hπ : IsLocalHomeomorph (projection (A.localCocycle (.inl v))))
    (hOpen : IsOpen (A.liftedLevel (.inl v) : Set (A.localCocycle (.inl v)).Extension)) :
    IsCompact (A.liftedLevel (.inl v) : Set (A.localCocycle (.inl v)).Extension) := by
  let w : V := .inl v
  let L := A.liftedLevel w
  let p : L → GeneralLinear r (E w) := fun x => projection (A.localCocycle w) x.val
  let I := GeneralLinearGroup.integralSubgroup (Fin r) (O w)
  have hlevel : adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r w = I := by
    simp only [adelicTameLinearLevel, w, hv, ite_true, I]
  have hpinj : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    have ha := ((A.mem_liftedLevel_iff w a.val).mp a.property).1
    have hb := ((A.mem_liftedLevel_iff w b.val).mp b.property).1
    exact NormalizedTwoCocycle.Extension.ext (ha.trans hb.symm) hab
  have hpemb : IsOpenEmbedding p :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hπ.continuous.comp continuous_subtype_val) hpinj (hπ.isOpenMap.domRestrict hOpen)
  have hp : p '' Set.univ = (I : Set (GeneralLinear r (E w))) := by
    rw [← hlevel]
    ext g
    constructor
    · rintro ⟨a, -, rfl⟩
      exact ((A.mem_liftedLevel_iff w a.val).mp a.property).2
    · intro hg
      exact ⟨⟨A.levelLift w ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩, Set.mem_univ _, rfl⟩
  have : T2Space (E w) :=
    inferInstanceAs (T2Space (HeightOneSpectrum.adicAbv K v).Completion)
  have hL : IsCompact (Set.univ : Set L) := by
    rw [hpemb.isEmbedding.isCompact_iff, hp]
    exact GeneralLinearGroup.isCompact_integralSubgroup (Fin r) (O w)
      (isCompact_kpNumberFieldIntegralRings_inl v)
  convert hL.image (continuous_subtype_val : Continuous (Subtype.val : L → _)) using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩, fun ⟨a, _, h⟩ => h ▸ a.property⟩


private theorem eventually_liftedLevel_mem {U : Set A.cocycle.Extension}
    (hU : U ∈ @nhds _ A.adelicTopology 1) :
    ∀ᶠ i in cofinite, ∀ k ∈ A.liftedLevel i, A.localEmbedding i k ∈ U := by
  obtain ⟨S, hS⟩ := A.exists_finset_coverMap_mem_of_mem_nhds_one hU
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi k hk
  refine hS (RestrictedProduct.mulSingle A.liftedLevel i k) (fun j => ?_) (fun j hj => ?_)
  · by_cases h : j = i
    · subst j
      rwa [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
      exact (A.liftedLevel j).one_mem
  · exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h => hi (h ▸ hj))

variable [∀ v, IsTopologicalGroup (A.localCocycle v).Extension] [NeZero n]

set_option maxHeartbeats 1500000 in
private theorem eventually_kp_spherical_of_equiv
    {σ₀ : RationalGL K r →* A.cocycle.Extension}
    (hr : r ≠ 0)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection A (σ₀ γ) = AdelicGL.rational K r γ)
    (hOpen : ∀ᶠ v in cofinite, IsOpen (A.liftedLevel v : Set (A.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (A.localCocycle v)))
    {ν : Measure (KPAutomorphicQuotient A σ₀)} (hν : IsKPQuotientRightInvariant A σ₀ ν)
    [IsFiniteMeasure ν] (X : Submodule ℂ (Lp ℂ 2 ν)) (hX : X ≠ ⊥) :
    ∀ᶠ v : Langlands.Global.FinitePlace K in cofinite,
      Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n ∧
      ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F] {m : ℕ}
        (σ : CentralTwoCocycle (GeneralLinear m F) (rootsOfUnity n F))
        (D : LocalSplitData (projection σ))
        (e : (A.localCocycle (.inl v)).Extension ≃* σ.Extension),
        @IsHomeomorph _ _ _ D.topology e →
        ∀ j : σ.Extension →* A.cocycle.Extension,
          (∀ x, j x = A.localEmbedding (.inl v) (e.symm x)) →
        letI := D.topology
        let L := (A.liftedLevel (.inl v)).map e.toMonoidHom
        IsOpen (L : Set σ.Extension) ∧ IsCompact (L : Set σ.Extension) ∧
        ∀ (U : Type) [AddCommGroup U] [Module ℂ U]
          (π : Representation ℂ σ.Extension U),
          IsSmooth π → IsKPL2RightTranslationIsotypic ν hν π j X → fixedVectors π L ≠ ⊥ := by
  let := A.adelicTopology
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  let R := kpL2RightAction ν hν
  let B : A.cocycle.Extension →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
    { toFun := fun g => (kpL2RightTranslate ν hν g).toContinuousLinearMap
      map_one' := by
        ext1 x
        exact LinearMap.congr_fun (map_one R) x
      map_mul' := by
        intro g g'
        ext1 x
        exact LinearMap.congr_fun (map_mul R g g') x }
  have hcont : ∀ x, Continuous fun g => B g x :=
    continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr (fun a => Subtype.ext a.property)
  have hU : {g | ‖B g w - w‖ < ‖w‖ / 2} ∈ 𝓝 (1 : A.cocycle.Extension) := by
    apply (isOpen_lt ((hcont w).sub continuous_const).norm continuous_const).mem_nhds
    change ‖B 1 w - w‖ < ‖w‖ / 2
    rw [map_one, one_apply_eq_self, sub_self, norm_zero]
    exact half_pos (norm_pos_iff.mpr hne)
  have hco : Tendsto (Sum.inl : Langlands.Global.FinitePlace K → V) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  filter_upwards [hco.eventually (eventually_kpNumberFieldTamePlaces n), hco.eventually hOpen,
    hco.eventually (eventually_liftedLevel_mem A hU)] with v hv ho hm
  refine ⟨hv, ?_⟩
  intro F _ _ _ _ m σ D e he j hj
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F m
  have := D.t2Space
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  let L := (A.liftedLevel (.inl v)).map e.toMonoidHom
  have hLo : IsOpen (L : Set σ.Extension) := he.isOpenMap _ ho
  have hLc : IsCompact (L : Set σ.Extension) :=
    (isCompact_kpLiftedLevel A v hv (hπ _) ho).image he.continuous
  refine ⟨hLo, hLc, ?_⟩
  intro U _ _ π hsm hi
  have hes : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr he.isOpenMap
  have hjc : Continuous j := by
    rw [show j = (A.localEmbedding (.inl v)).comp e.symm.toMonoidHom from MonoidHom.ext hj]
    exact (A.continuous_localEmbedding hOpen _).comp hes
  refine fixedVectors_ne_bot_of_near_invariance (B.comp j)
    (fun g x => (kpL2RightTranslate ν hν (j g)).norm_map x)
    (fun x => (hcont x).comp hjc) ⟨L, hLo⟩ hLc w hne ?_ π hsm ?_
  · rintro _ ⟨x, hx, rfl⟩
    change ‖B (j (e x)) w - w‖ ≤ ‖w‖ / 2
    rw [hj, e.symm_apply_apply]
    exact le_of_lt (hm x hx)
  · refine Submodule.topologicalClosure_mono ?_ (hi.2 hw)
    exact iSup_le fun T => iSup_le fun hT => le_iSup_of_le T (le_iSup_of_le hT.2 le_rfl)

end Level

private theorem twisted_embedding_eq {G H L W : Type} [Group G] [Group H] [Group L] [Group W]
    (e : G ≃* H) (f : L ≃* H) (ι : G →* W) (j₀ : H →* W)
    (h₀ : ∀ y, j₀ y = ι (e.symm y)) (j : L →* W) (hj : j = j₀.comp f.toMonoidHom) :
    ∀ x, j x = ι ((e.trans f.symm).symm x) := by
  subst j
  exact fun x => h₀ (f x)

set_option maxHeartbeats 1800000 in
/-- All smooth isotypic local components of a nonzero subspace have nonzero
lifted-level invariants outside a common finite set of places. -/
theorem kpDiscreteSphericalComponent : KPDiscreteSphericalComponentStatement := by
  intro K _ _ n _ hζ r' c hc ρ J hJ s hs hcoeff hTor _ _ A hOpen hπ ν hν hfin X hX
  filter_upwards [eventually_kp_spherical_of_equiv A (Nat.succ_ne_zero _)
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    hOpen hπ hν X hX] with v hv
  refine ⟨hv.1, ?_⟩
  intro e L D hD
  let e₀ := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  let f := kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ
  let j₀ := WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
  let j := kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs
  exact hv.2 (kpFinitePlaceTwistedCocycle hζ v c hc ρ) D e hD j
    (twisted_embedding_eq e₀ f (A.localEmbedding (.inl v)) j₀ (fun _ => rfl) j rfl)

end Langlands.KazhdanPatterson
