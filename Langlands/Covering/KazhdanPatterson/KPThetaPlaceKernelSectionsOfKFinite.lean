import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPResidueAverageIsotypy
import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof

/-! # Vanishing on smooth pure tensors from the compact-finite kernel identity -/
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold Topology CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

open Langlands.GroupScheme.GeneralLinear Langlands.CompactRepresentativeWeights
open Langlands.FiniteVectors
open private weight_finite_span from Langlands.Covering.KazhdanPatterson.KPResidueAverageIsotypy

section Average

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω
local notation "𝒮₀" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

set_option maxHeartbeats 1800000 in
/-- For a fixed local vector, vanishing of the residue under every compact-finite
intertwiner implies vanishing under every smooth intertwiner. -/
theorem residue_intertwiner_eq_zero_of_archimedeanFinite [Finite A] (hr : 0 < r)
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (j : G →* E)
    (hcomm : ∀ g (b : infiniteCompactPreimage p), Commute (j g) (b : E))
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ 𝒮, ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ)
    (θ : (E → ℂ) → E → ℂ) (hθ : IsKPExceptionalResidue D 𝒮 Λ Eis U θ)
    (x : V) (hvan : ∀ T ∈ rightTranslationIntertwiners ρ j 𝒮₀, θ (T x) = 0)
    (T : V →ₗ[ℂ] E → ℂ) (hT : T ∈ rightTranslationIntertwiners ρ j 𝒮) : θ (T x) = 0 := by
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  have hsmooth := smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  let : Smooth (kpLinearScheme K r).X.hom := hsmooth.smooth
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hstd : GroupScheme.IsClosedSubgroup
      (GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)) := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  have : T2Space D.cocycle.Extension := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  let Kinf := kpArchimedeanCompact K r
  let B := infiniteSubgroupPreimage (kpCoverProjection D) Kinf
  have hB_eq : B = infiniteCompactPreimage (kpNumberFieldAdelicProjection D) := by
    change infiniteSubgroupPreimage (kpCoverProjection D) (kpArchimedeanCompact K r) = _
    unfold kpArchimedeanCompact
    rw [infiniteSubgroupPreimage_generalLinear, generalLinearMatrixProjection_kpCoverProjection]
    rfl
  have hBc : IsCompact (B : Set D.cocycle.Extension) := by
    rw [hB_eq]
    exact (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ).isCompact_preimage
      ((isCompact_standardInfiniteCompact K r).image (AdelicGL.ofInfinite K r).continuous)
  have hB (k : B) : (kpNumberFieldAdelicProjection D) k ∈ standardCompact K r := by
    have hk : (k : D.cocycle.Extension) ∈ infiniteCompactPreimage (kpNumberFieldAdelicProjection D) := hB_eq ▸ k.property
    obtain ⟨k', hk', hkk'⟩ := hk
    rw [← hkk']
    change (AdelicGL.ofInfinite K r) k' ∈ standardCompact K r
    apply (mem_standardCompact_iff K r _).mpr
    exact ⟨by rw [AdelicGL.infinite_ofInfinite]; exact hk',
      by rw [AdelicGL.ofInfinite_eq_pair, AdelicGL.finite_pair]; exact one_mem _⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  let m : Measure B := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure m :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))⟩
  have hav (f) (hf : f ∈ 𝒮) (a : C(B, ℂ)) :=
    kpExceptionalResidueCompactAverage D c hOpen hπ hA σ hσ B m hr hstd hsmooth hcalc hB hω hl Eis U
      (fun z hz v hv => hdom z hz v hv _ (isFlatBorelFamily_flatBorelFamily p v)) hmer Λ hΛ θ hθ f hf a
  have hc (v : V) (y : E) : Continuous fun b : B => T v (y * b) :=
    (hT.1 v).1.1.comp (continuous_const.mul continuous_subtype_val)
  funext y
  let F : C(B, ℂ) := ⟨fun b => θ (T x) (y * b), (hav _ (hT.1 x) 0).2.1 y⟩
  suffices h : F = 0 by simpa [F] using DFunLike.congr_fun h (1 : B)
  apply Analysis.CompactHeightAverage.eq_of_finiteWeights m
  intro a ha
  let R : V →ₗ[ℂ] E → ℂ :=
    { toFun := fun v => coverRightCompactKernelAverage B m a (T v)
      map_add' := by
        intro u v
        rw [map_add]
        funext z
        change (∫ b : B, a b * (T u (z * b) + T v (z * b)) ∂m) = _
        simp_rw [mul_add]
        rw [integral_add (f := fun b : B => a b * T u (z * b))
          (g := fun b : B => a b * T v (z * b))
          ((a.continuous.mul (hc u z)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((a.continuous.mul (hc v z)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
        rfl
      map_smul' := by
        intro d u
        rw [map_smul]
        funext z
        change (∫ b : B, a b * (d * T u (z * b)) ∂m) = d * ∫ b : B, a b * T u (z * b) ∂m
        simp_rw [mul_left_comm _ d, integral_const_mul] }
  have hR : R ∈ rightTranslationIntertwiners ρ j 𝒮₀ := by
    constructor
    · intro v
      apply (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).mpr
      exact ⟨(hav _ (hT.1 v) a).1, InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage
        Kinf m a (⟨T v, (hT.1 v).1.1⟩ : C(E, ℂ)) (weight_finite_span a ha)⟩
    · intro g v
      change coverRightCompactKernelAverage B m a (T (ρ g v)) = _
      rw [hT.2 g v]
      funext z
      have hb (b : B) : Commute (j g) (b : E) :=
        hcomm g ⟨b, by rw [← hB_eq]; exact b.property⟩
      change (∫ b : B, a b * T v (z * b * j g) ∂m) = ∫ b : B, a b * T v (z * j g * b) ∂m
      simp_rw [mul_assoc, fun b : B => (hb b).eq]
  have hz := (hav _ (hT.1 x) a).2.2.symm.trans (hvan R hR)
  simp only [ContinuousMap.zero_apply, mul_zero, integral_zero]
  exact congrFun hz y

end Average

end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson

universe u
open Langlands.Automorphic NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Main

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "σR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "hσR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "gv" => kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

/-- The compact-finite kernel identity suffices for the smooth pure tensor assertion. -/
def KPThetaPlaceKernelSectionsOfKFinite : Prop :=
  KPExceptionalGlobalKernelKFiniteStatement.{u} → KPThetaPlaceKernelSectionsStatement.{u}

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
/-- Vanishing on smooth pure tensors by testing all compact-finite averages. -/
theorem kpThetaPlaceKernelSections_of_kFinite : KPThetaPlaceKernelSectionsOfKFinite.{u} := by
  intro hK
  classical
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε ω l hω hl hexc χ hχ Λ hΛ Eis
    U hEis hEisMer θ hθ H hH hcH hB ω' hω'
  have hA₀ : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hμA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  refine ⟨Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩,
    fun S hS w hw f hf hf0 Φ hΦ1 hpure hlevel μv hμv φ hφ hkerφ => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = .inl v := by
    rcases w with v | w
    · exact ⟨v, rfl⟩
    · exact absurd (hS (Finset.mem_map_of_mem _ (Finset.mem_univ w))) hw
  obtain ⟨g₀, hg₀⟩ : ∃ g, f g ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (funext h)
  obtain ⟨b, rfl⟩ := (D₀).coverMap_surjective g₀
  have hb : Φ (.inl v) (b (.inl v)) ≠ 0 := by
    intro h0
    apply hg₀
    rw [hpure b]
    exact finprod_eq_zero _ (.inl v) h0
      ((D₀).mulSupport_finite_of_eq_one S.finite_toSet hΦ1 b)
  obtain ⟨Dv, hDv⟩ := exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v (hπ _)
  let : TopologicalSpace (σv).Extension := Dv.topology
  have hΦT := mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ c hc ρ hJ s hs v
  have hΦc : Continuous Φv := hDv.continuous
  have hΦs : Continuous (Φv).symm := by
    have h : ((Φv).symm : _ → _) = (hDv.homeomorph Φv).symm := by
      funext y
      apply (Φv).injective
      rw [MulEquiv.apply_symm_apply]
      exact ((hDv.homeomorph Φv).apply_symm_apply y).symm
    rw [h]
    exact (hDv.homeomorph Φv).continuous_symm
  let P := starPrincipalSeriesCharacter (Dσ := Dv)
    (εσ := kpFinitePlaceCoefficientCharacter hζ v ε hε)
    hH hΦT hOpen hΦs ω' hω'.1 (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω hω')
  have hH' : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) = Φv z :=
    fun z hz => ⟨⟨⟨Φv z, (hΦT z).mp (hH.1 _ hz)⟩, by
      change (Φv).symm (Φv z) ∈ H _
      rw [MulEquiv.symm_apply_apply]
      exact hz⟩, rfl⟩
  have hHP : ∀ a : P.subgroup,
      (Φv).symm ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) ∈ H (.inl v) :=
    fun a => a.2
  have hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dv hnv a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D₀ H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D₀ H _ (hHP a))⟩ : ℂ) :=
    fun a => (congrArg (· * (P.character a : ℂ)) (kpBorelHalfModulus_eq_borelHalfModulus hζ c hc
      ρ hJ s hs v Dv a.1 _)).trans (mul_comm _ _)
  obtain ⟨x, hx⟩ := exists_scalarValue_eq_comp_kpFinitePlaceCoverEquiv_symm hζ c hc ρ hJ s hs v Dv
    hDv P hHP hchar hφ
  obtain ⟨T, hT, hTx⟩ := exists_rightTranslationIntertwiner_of_pureTensor hζ c hc ρ hJ s hs hcoeff v
    hTor hOpen hπ hε hω hH hω' Dv hΦc P hH' hHP hchar hf S Φ hΦ1 hpure hlevel b hb
  obtain ⟨f', hf', hT1, hT2, hT3⟩ := hTx x
  have hupd : (fun k => P.scalarValue hnv x (Φv k)) = φ := by
    funext k
    rw [hx]
    exact congrArg φ ((Φv).symm_apply_apply k)
  rw [hupd] at hT2
  refine ⟨T x, hT.1 x, f', hf', hT1, hT2, hT3, ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hφ0 : φ = 0 := funext fun g =>
      (kpLocalLongIntertwiningIntegral_of_rank_zero _ hA₀ _ μv φ g).symm.trans (hkerφ g)
    have hx0 : x = 0 := P.eq_zero_of_scalarValue_eq_comp hnv x hx hφ0
    have hlin := hθ.map_add_smul D₀ c hOpen hπ hA₀ σR hσR ω hω hl hEis hEisMer hΛm
    rw [hx0, map_zero]
    simpa only [zero_smul] using hlin.2 0 0 (Submodule.zero_mem _)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
    have hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (m + 1)) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩ :=
      fun z hz => hω'.2.1 ⟨_, hz⟩
    have hdiag := kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
    have hexcv := kpExceptionalLocalComponent K n hζ (m + 1) c hc ρ J hJ s hs hcoeff ω hexc v
      P.centralCharacter hP hdiag
    have hPR := P.powerRootCondition_of_norm hnv (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
      c (kpFinitePlace_rootsOfUnity_pow v) hdiag (π := kpFiniteUniformizer v)
      (w := (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) fun i j hij _ =>
        norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σv
          (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_rootsOfUnity_pow v)
          hdiag P.centralCharacter hexcv (kpFiniteUniformizer_ord v) hij
    have hg := projection_kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v
    let μf : @Measure (NumberField.HeightOneSpectrum.adicAbv K v).Completion
        (borel (NumberField.HeightOneSpectrum.adicAbv K v).Completion) := μv
    obtain ⟨I, hI⟩ := exists_hasKPIntertwiningIntegral_coordinate
      (F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion) (D := Dv) hnv μf hμv.1
      (kpFiniteUniformizer_ord v) _ _ rfl P gv hg hPR
    have hμ := (isKPIntertwiningHaarMeasure_kpInversionMeasure (D := Dv) hnv hg μf hμv.1).1
    have hψ := integral_kpInversionMeasure_eq_zero_of_kpLocalLongIntertwiningIntegral hζ c hc ρ hJ s
      hs v Dv μv hμv.1 hkerφ
    have hIx : I x = 0 := HasKPIntertwiningIntegral.apply_eq_zero_of_integral_eq_zero hnv hI hx hψ
    have hcomm (g) (a : infiniteCompactPreimage (kpNumberFieldAdelicProjection D₀)) :
        Commute (jv g) (a : (D₀).cocycle.Extension) := by
      obtain ⟨y, _, hy⟩ := a.property
      have ha := mem_localCommutant_of_eq_ofInfinite D₀ v (w := a.val) (x := y) hy.symm
      exact ((D₀).mem_localCommutant.mp ha) _
    refine residue_intertwiner_eq_zero_of_archimedeanFinite D₀ c hOpen hπ hA₀ σR hσR hr
      (P.principalSeries hnv).obj.representation jv hcomm hω hl Eis U hEis hEisMer Λ hΛm θ hθ x ?_ T hT
    intro R hR
    obtain ⟨Ĩ, hlin, hprop⟩ := exists_longMap_kFinite D₀ c hOpen hπ hA₀ σR hσR ω hμA
      (hK K n hζ (m + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
      (kpEisensteinContinuationKFinite K n hζ (m + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε
        (adeleCovolumeHaar K) hε hμA)
      hω hl hexc hχ hΛ (Eis := Eis) (U := U) (fun ν hν u hu => hEis ν hν u hu.1) (fun u hu => hEisMer u hu.1)
      (θ := θ) (fun u hu => hθ u hu.1)
    have hRx := hR.1 x
    with_reducible
      exact (hprop (R x) hRx).2.2.mpr (longMap_eq_zero_kFinite hζ c hc ρ hJ s hs hOpen hπ
        σR hσR ω hε hl hexc (Ĩ := Ĩ) hlin (fun u hu => (hprop u hu).1) (fun u hu => (hprop u hu).2.1)
        v Dv P hP (g := gv) hg («μ» := kpInversionMeasure Dv hnv hg μf) hμ
        (I := I) hI (T := R) hR (x := x) hIx)

end Main

end Langlands.KazhdanPatterson
