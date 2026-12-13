import Langlands.Covering.KazhdanPatterson.KPRankTwoThetaPlaceEquivariance
import Langlands.Covering.KazhdanPatterson.KPRankTwoSphericalWhittakerAveraging
import Langlands.Covering.KazhdanPatterson.KPExceptionalSphericalAveragingStatement
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntegralComparison
import Langlands.Covering.KazhdanPatterson.SplittingGerms
import Langlands.Covering.KazhdanPatterson.KPTameExceptionalRealization
import Langlands.Covering.KazhdanPatterson.KPIwahoriWeylCoordinates

/-! # Torus equivariance of the Whittaker coefficients of residues at an unramified place -/

noncomputable section

universe u

namespace Langlands.KazhdanPatterson

open Filter Set
open scoped _root_.Topology

section IntegralDiagonal

open GeneralLinear.Iwasawa (diagonalUnits)

variable {F : Type*} [Field F] [ValuativeRel F] {r : ℕ}

/-- A diagonal matrix whose diagonal entries are units of the valuation ring lies in the
integral linear group. -/
theorem diagonalUnits_mem_integralSubgroup_of_mem_unitGroup (a : Fin r → Fˣ)
    (ha : ∀ i, a i ∈ FML.unitGroup F) :
    diagonalUnits a ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) := by
  have hEntry (b : Fin r → Fˣ) (hb : ∀ i, b i ∈ FML.unitGroup F) (i j : Fin r) :
      diagonalUnits b i j ∈ FML.ringOfIntegers F := by
    rw [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
    split
    · have h := (Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) (b i)).mp (hb i)
      exact h.le
    · exact (FML.ringOfIntegers F).zero_mem
  refine (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr ⟨hEntry a ha, ?_⟩
  rw [← map_inv]
  exact hEntry a⁻¹ (fun i => (FML.unitGroup F).inv_mem (ha i))

end IntegralDiagonal

section IntegralRadicalMeasure

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open _root_.MeasureTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- For normalized integral splitting data, the intersection `N*₊ ∩ K*` of the lifted unipotent
radical of the Borel subgroup with the lifted integral subgroup is compact, so it carries a Haar
probability measure. -/
theorem exists_isProbabilityMeasure_kpBorelRadical_inf_lift_range
    (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    letI := D.topology
    let N₀ : Subgroup σ.Extension := kpBorelRadical D hn ⊓ D.lift.range
    letI : MeasurableSpace N₀ := borel N₀
    ∃ μN : Measure N₀, μN.IsHaarMeasure ∧ IsProbabilityMeasure μN := by
  let := D.topology
  intro N₀
  let : MeasurableSpace N₀ := borel N₀
  have := D.isTopologicalGroup
  have : BorelSpace N₀ := ⟨rfl⟩
  have hc : IsCompact (N₀ : Set σ.Extension) :=
    hD.compact_open.1.inter_left (kpParabolicTriple σ D hn (BlockShape.singletons r)).closed_U
  have : CompactSpace N₀ := isCompact_iff_compactSpace.mp hc
  let C : TopologicalSpace.PositiveCompacts N₀ := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.haarMeasure C, inferInstance, ⟨Measure.haarMeasure_self⟩⟩

end IntegralRadicalMeasure

section UnramifiedRealization

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open _root_.MeasureTheory

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "ev" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

set_option hygiene false in
local notation "Dint" => WeilHilbertSymbol.kpFinitePlaceIntegralSplitData hζ v c hc ρ hJ s hs hv

variable (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- At a finite place `v` with `|n|_v = 1`, the normalized absolute value of `n` is one. -/
theorem kpFinitePlace_residueNormalizedAbsoluteValue_natCast (v : HeightOneSpectrum (𝓞 K))
    (hv : (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    LocalField.residueNormalizedAbsoluteValue Fv ((n : ℕ) : Fv) = 1 := by
  have hn : ((n : ℕ) : Fv) ≠ 0 := kpFinitePlace_natCast_ne_zero v
  have hinv := WeilHilbertSymbol.kpFinitePlace_inv_degree_mem_integer (n := n) v hv
  have hint : ((n : ℕ) : Fv) ∈ (ValuativeRel.valuation Fv).integer :=
    natCast_mem _ n
  have hunit : Units.mk0 ((n : ℕ) : Fv) hn ∈ FML.unitGroup Fv := by
    rw [FML.unitGroup, Valuation.mem_unitGroup_iff]
    have h1 : ValuativeRel.valuation Fv ((n : ℕ) : Fv) ≤ 1 := hint
    have h2 : ValuativeRel.valuation Fv ((n : ℕ) : Fv)⁻¹ ≤ 1 := hinv
    rw [map_inv₀] at h2
    exact le_antisymm h1 (inv_le_one₀ ((Valuation.pos_iff _).mpr hn) |>.mp h2)
  exact residueNormalizedAbsoluteValue_eq_one_of_mem_unitGroup hunit

set_option maxHeartbeats 2400000 in
/-- **The unramified exceptional local component, packaged for an isotypic space.** Let `ω` be a
continuous exceptional character of `kpPowerCenterPreimage D₀ c` equal to `ε` on the coefficients,
for the adelic cover `D₀` of `GL_{r+1}` built with the Hilbert symbol of Kazhdan and Patterson.
Let `v` be a finite place with `|n|_v = 1` where the projection of the local cover is a local
homeomorphism, such that `ω` is trivial on the image of the lifted integral level at `v`, and let
`W'` satisfy `IsKPFinitePlaceExceptionalIsotypic` at `v`. Assume Theorem I.4.3 of Kazhdan and
Patterson (`KPExceptionalSphericalAveragingStatement`). Then, for the integral splitting data
`D_v = WeilHilbertSymbol.kpFinitePlaceIntegralSplitData`, there are inducing data `Q` and a
genuine smooth representation `V` of the local cover such that the central character of `Q` is
`^{w₀}ω` through `j_v`, every vector of `V` fixed by the lifted integral subgroup `K*` satisfies
the averaging formula `∫_{N*₊ ∩ K*} π(k z) v₀ dk = Q(z) δ_B^{1/2}(z) v₀` (after any linear
functional) for every weakly dominant `z` in the centre of the covered torus, and `W'` is isotypic
of type `V` under right translation through `j_v`. Here `V = V₀(ω_v)` is the image of the standard
intertwining integral at inducing data with central character `ω ∘ j_v`, and `Q` is the Weyl twist
of those inducing data. -/
theorem kpFinitePlaceUnramifiedRealization_of_isotypic [CompactSpace (AdeleQuotient K)]
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hωc : letI := (D₀).adelicTopology; Continuous ω)
    (hωε : ∀ a : rootsOfUnity n K, ω ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ c a⟩ = ε a)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω) (v : HeightOneSpectrum (𝓞 K))
    (hπv : IsLocalHomeomorph (projection ((D₀).localCocycle (.inl v))))
    (hv : (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hlev : ∀ x : (σv).Extension, (ev).symm x ∈ (D₀).liftedLevel (.inl v) →
      ∀ hx : jv x ∈ kpPowerCenterPreimage D₀ c, ω ⟨_, hx⟩ = 1)
    (hsph : KPExceptionalSphericalAveragingStatement.{u})
    (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hiso : IsKPFinitePlaceExceptionalIsotypic hζ c hc ρ hJ s hs ε hε ω v W') :
    ∃ (Q : KPPrincipalSeriesCharacter σv (Dint) (kpFinitePlaceCoefficientCharacter hζ v ε hε))
      (V : KPGenuineSmoothRep.{u, u} σv (Dint).topology
        (kpFinitePlaceCoefficientCharacter hζ v ε hε)),
      (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c),
        Q.centralCharacter z = kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩) ∧
      (letI := (Dint).topology
        let N₀ : Subgroup (σv).Extension :=
          kpBorelRadical (Dint) (kpFinitePlace_natCast_ne_zero v) ⊓ (Dint).lift.range
        letI : MeasurableSpace N₀ := borel N₀
        ∀ (μN : Measure N₀), μN.IsHaarMeasure → IsProbabilityMeasure μN →
        ∀ v₀ ∈ fixedVectors V.obj.representation (Dint).lift.range,
        ∀ z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv),
          (∀ i j : Fin (r + 1), i < j → LocalField.residueNormalizedAbsoluteValue Fv
            ((kpTorusCoordinates σv z.val i : Fv) / (kpTorusCoordinates σv z.val j : Fv)) ≤ 1) →
          ∀ ℓ : Module.Dual ℂ V.obj,
            ∫ k : N₀, ℓ (V.obj.representation ((k : (σv).Extension) * z.val.val) v₀) ∂μN =
              (Q.centralCharacter z : ℂ) *
                (kpBorelHalfModulus (Dint) (kpFinitePlace_natCast_ne_zero v) z.val : ℂ) *
                  ℓ v₀) ∧
      (letI := (Dint).topology; IsRightTranslationIsotypic V.obj.representation jv W') := by
  classical
  have hζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have hn : ((n : ℕ) : Fv) ≠ 0 := kpFinitePlace_natCast_ne_zero v
  have hA : ∀ a : rootsOfUnity n Fv, a ^ n = 1 := kpFinitePlace_rootsOfUnity_pow v
  have hσv : ∀ t u : Fin (r + 1) → Fvˣ,
      σv (diagonalUnits t, diagonalUnits u) = torusPairing Hv c t u :=
    kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hD := WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
    hζ v c hc ρ hJ s hs hv
  -- The topology of the integral splitting data makes `ev` a homeomorphism.
  obtain ⟨Dr, hhomeo_r, -⟩ :=
    kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε hOpen hcoeff ω hωc
      hωε hωe v hπv
  have htop : (Dint).topology = Dr.topology :=
    LocalSplitData.topology_eq_of_powerMapOpenAtOne
      (localFieldPowerMapOpenAtOne_generalLinear n hn (r + 1))
      (σv).ker_projection_le_center ((σv).ker_projection_pow n hA) _ _
  have hhomeo : @IsHomeomorph _ _ _ (Dint).topology ev := by
    rw [htop]
    exact hhomeo_r
  have hΦc : @Continuous _ _ (Dint).topology _ (ev).symm :=
    ((@Equiv.isHomeomorph_iff _ _ _ (Dint).topology (ev).toEquiv).mp hhomeo).2
  -- Inducing data with central character `ω ∘ j_v`.
  let M := leviPreimage (BlockShape.singletons (r + 1)) σv
  have hmem : ∀ z : Subgroup.center M, jv z.1.1 ∈ kpPowerCenterPreimage D₀ c :=
    kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff v
  let χ : Subgroup.center M →* ℂˣ := kpFinitePlaceLocalComponent hζ c hc ρ hJ s hs hcoeff ω v
  have hχapp : ∀ z, χ z = ω ⟨jv z.1.1, hmem z⟩ := fun z => rfl
  have hχc : letI := (Dint).topology; Continuous χ := by
    let := (Dint).topology
    let := (D₀).adelicTopology
    have hj : Continuous jv := ((D₀).continuous_localEmbedding hOpen (.inl v)).comp hΦc
    exact hωc.comp ((hj.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      (fun z => hmem z))
  have hχε : ∀ a, χ ⟨_, leviPreimageCoefficientInclusion_mem_center
      (BlockShape.singletons (r + 1)) σv a⟩ =
        (kpFinitePlaceCoefficientCharacter hζ v ε hε).val a := by
    intro a
    have hj : jv (inl σv a) = inl (D₀).cocycle ((kpFinitePlaceCoefficientEquiv hζ v).symm a) :=
      localEmbedding_kpFinitePlaceCoverEquiv_symm_inl hζ c hc ρ hJ s hs v a
    change ω ⟨jv (inl σv a), _⟩ = ε ((kpFinitePlaceCoefficientEquiv hζ v).symm a)
    rw [← hωε]
    exact congrArg ω (Subtype.ext hj)
  have hex := KPPrincipalSeriesCharacter.exists_centralCharacter_eq σv (Dint) hn
    (kpFinitePlaceCoefficientCharacter hζ v ε hε) χ hχc hχε
  obtain ⟨P, hP⟩ := hex
  have hcentral : ∀ (z : Subgroup.center M) (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c),
      P.centralCharacter z = ω ⟨_, hz⟩ := fun z hz =>
    (DFunLike.congr_fun hP z).trans (hχapp z)
  have hexc := kpExceptionalLocalComponent K n hζ (r + 1) c hc ρ J hJ s hs hcoeff ω hωe v
    P.centralCharacter hcentral hσv
  -- The central character is trivial on the lifted integral subgroup.
  have hlift : ∀ z : Subgroup.center M, z.1.1 ∈ (Dint).lift.range →
      P.centralCharacter z = 1 := by
    intro z hz
    rw [hcentral z (hmem z)]
    exact hlev _
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff hζ v c hc ρ hJ s hs
        hv _).mpr hz) (hmem z)
  have hunr : IsKPUnramifiedCentralCharacter σv Hv c hA hσv P.centralCharacter := by
    intro t ht
    apply hlift
    have hk : diagonalUnits (t ^ n) ∈ (Dint).base := by
      change _ ∈ (Dint).base.toSubgroup
      rw [hD.1]
      exact diagonalUnits_mem_integralSubgroup_of_mem_unitGroup _ (fun i => pow_mem (ht i) n)
    exact ⟨⟨_, hk⟩, hD.2.1 ⟨_, hk⟩ ⟨_, rfl⟩⟩
  have hnorm : IsKPNormalizedCentralCharacter σv (Dint) P.centralCharacter :=
    fun z _ hz => hlift z hz
  -- The standard intertwining integral at the normalized permutation section.
  let g : (σv).Extension := sectionMap σv (GeneralLinear.permutation (r + 1) Fv Fin.revPerm)
  have hg : projection σv g = GeneralLinear.permutation (r + 1) Fv Fin.revPerm :=
    NormalizedTwoCocycle.Extension.projection_sectionMap _ _
  have hgK : g ∈ (Dint).lift.range := permutationSection_mem_range hD Fin.revPerm
  have hμex := exists_kpIntertwiningHaarMeasure σv (Dint) hn g
  obtain ⟨μ, hμ⟩ := hμex
  have himg : KPExceptionalImageAtCover σv Hv c hn hA hσv :=
    kpExceptionalImage Fv (r + 1) n hζv hn Hv (Or.inr (by
      unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
      with_reducible_and_instances rfl)) c (hc (.inl v))
      (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) (Nat.succ_pos r) hσv
  have hIex := himg (Dint) (kpFinitePlaceCoefficientCharacter hζ v ε hε) P hexc g hg μ hμ
  obtain ⟨⟨I, hI⟩, -⟩ := hIex
  -- Theorem I.4.3 at `v`.
  have havg : KPExceptionalSphericalAveragingAtCover σv Hv c hn hA hσv :=
    hsph Fv (r + 1) n hζv hn Hv (Or.inr (by
      unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
      with_reducible_and_instances rfl)) c (hc (.inl v))
      (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) (Nat.succ_pos r)
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) hσv
  have havg0 := havg (Dint) (kpFinitePlaceCoefficientCharacter hζ v ε hε) hD P hexc hunr hnorm
    g hg hgK
  have hiso0 := hiso (Dint) hhomeo P hcentral g hg
  have hQ : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c),
      (P.weylTwist hg).centralCharacter z =
        kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩ := by
    intro z hz
    rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist]
    with_reducible_and_instances exact
      (kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding hζ c hc ρ hJ s hs v
      σ hσ ω (kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω)
      ((isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω _).mpr rfl)
      P.centralCharacter hcentral hg z hz).symm
  exact ⟨P.weylTwist hg, _, hQ, by with_reducible exact havg0 μ hμ I hI,
    by with_reducible exact hiso0 μ hμ I hI⟩

end UnramifiedRealization

section UnramifiedPlaceEquivariance

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection inl)
open _root_.MeasureTheory

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "ev" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Dint" => WeilHilbertSymbol.kpFinitePlaceIntegralSplitData hζ v c hc ρ hJ s hs hv

omit [CompactSpace (AdeleQuotient K)] in
/-- At a finite place `v` with `|n|_v = 1`, an element of the lifted unipotent radical of the
Borel subgroup of the local cover of `GL₂` that lies in the lifted integral subgroup of the
integral splitting data is carried by `j_v` to the lift, under every lift `L` of the adelic upper
unipotent radical, of the unipotent matrix whose upper entry is the adele supported at `v` with an
integral component `t`. -/
theorem exists_norm_le_one_kpFinitePlaceAdelicEmbedding_eq_of_mem_lift_range
    (v : HeightOneSpectrum (𝓞 K))
    (hv : (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    {x : (σv).Extension} (hx : x ∈ kpBorelRadical (Dint) (kpFinitePlace_natCast_ne_zero v))
    (hxK : x ∈ (Dint).lift.range) :
    ∃ t : Fv, ‖t‖ ≤ 1 ∧
      ∀ L : AdelicBlockUnipotent K 1 1 →* (D₀).cocycle.Extension,
        IsUnipotentLift (kpNumberFieldAdelicProjection D₀) (show 1 + 1 = 2 from rfl) L →
        jv x = L (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)) := by
  have hD := WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
    hζ v c hc ρ hJ s hs hv
  have hx' : x ∈ @ClosedSemidirect.Triple.U _ _ (Dint).topology
      (kpParabolicTriple _ (Dint) (kpFinitePlace_natCast_ne_zero v)
        (ProductLeviChamber.twoBlock 2 1 one_pos one_lt_two)) := by
    unfold kpBorelRadical at hx
    rwa [singletons_two_eq_twoBlock] at hx
  have hCex := exists_kpTwoBlockRadicalLift_eq (r := 1) _ (kpFinitePlace_natCast_ne_zero v)
    one_pos one_lt_two (show 1 + 1 = 1 + 1 from rfl) (Dint) hx'
  obtain ⟨C, rfl⟩ := hCex
  refine ⟨C 0 0, ?_, fun L hL => ?_⟩
  · obtain ⟨k, hk⟩ := hxK
    have hproj := projection_kpTwoBlockRadicalLift (r := 1) σv (kpFinitePlace_natCast_ne_zero v)
      one_pos one_lt_two (show 1 + 1 = 1 + 1 from rfl) (Multiplicative.ofAdd C)
    rw [← hk, (Dint).projects] at hproj
    have hentry : ((k.val : GeneralLinear 2 Fv) : Matrix (Fin 2) (Fin 2) Fv) 0 1 = C 0 0 := by
      rw [hproj]
      rfl
    have hkb : k.val ∈ GeneralLinearGroup.integralSubgroup (Fin 2) (FML.ringOfIntegers Fv) := by
      have hk' : k.val ∈ (Dint).base.toSubgroup := k.property
      rwa [hD.1] at hk'
    have hint := ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hkb).1 0 1
    rw [hentry] at hint
    have hO : C 0 0 ∈ kpNumberFieldIntegralRings (K := K) (.inl v) := by
      rw [kpNumberFieldIntegralRings_finite_eq (K := K) v]
      exact hint
    exact (mem_kpNumberFieldIntegralRings_iff_norm v (C 0 0)).mp hO
  · rw [kpFinitePlaceAdelicEmbedding_kpTwoBlockRadicalLift (r := 1) hζ v c hc ρ hJ s hs
      (kpFinitePlace_natCast_ne_zero v) one_pos one_lt_two _ hL C]
    congr 2
    ext i j
    fin_cases i
    fin_cases j
    rfl

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (σ : RationalGL K 2 →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K 2 γ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxHeartbeats 1600000 in
/-- **Torus equivariance at an unramified place of the Whittaker coefficients of an isotypic
space of residues.** Let `ω` be a continuous exceptional character of
`kpPowerCenterPreimage D₀ c` equal to `ε` on the coefficients, for the rank-two adelic cover `D₀`
built with the Hilbert symbol of Kazhdan and Patterson. Let `v` be a finite place with
`|n|_v = 1` such that `ω` is trivial on the image of the lifted integral level at `v`, and let
`ψ` be a continuous character of the adeles trivial on `K` and on the adeles supported at `v`
with integral component. Let `W'` be a space of continuous functions on the adelic cover, left
invariant under `σ`, which for every realization of the local component `V₀(ω_v)` is isotypic of
type `V₀(ω_v)` under right translation through `j_v`, and assume Theorem I.4.3 of Kazhdan and
Patterson (`KPExceptionalSphericalAveragingStatement`). Then every `φ ∈ W'` right invariant under
the image of the lifted integral level at `v` satisfies
`W φ (h j_v(z)) = ^{w₀}ω(j_v z) δ_B^{1/2}(j_v z) W φ (h)` for every weakly dominant central
element `z` of the covered torus at `v` and every `h` with diagonal projection `P` such that
`‖P₀₀,v / P₁₁,v‖_v ≤ 1`. Here `W` is the Whittaker coefficient, `^{w₀}ω` is
`kpEisensteinWeylCharacter` at the longest permutation and `δ_B^{1/2}` is `borelHalfModulus`. -/
theorem borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hωc : letI := (D₀).adelicTopology; Continuous ω)
    (hωε : ∀ a : rootsOfUnity n K, ω ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ c a⟩ = ε a)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω)
    (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w))) (v : HeightOneSpectrum (𝓞 K))
    (hv : (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hlev : ∀ x : (σv).Extension, (ev).symm x ∈ (D₀).liftedLevel (.inl v) →
      ∀ hx : jv x ∈ kpPowerCenterPreimage D₀ c, ω ⟨_, hx⟩ = 1)
    (hsph : KPExceptionalSphericalAveragingStatement.{u})
    (U : letI := (D₀).adelicTopology; UnipotentLiftFamily (kpNumberFieldAdelicProjection D₀) σ)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    (hψO : ∀ y : Fv, ‖y‖ ≤ 1 → ψ (kpAdeleSingle (.inl v) y) = 1)
    (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hW : letI := (D₀).adelicTopology; W' ≤ continuousRationalInvariantFunctions σ)
    (hiso : IsKPFinitePlaceExceptionalIsotypic hζ c hc ρ hJ s hs ε hε ω v W')
    {φ : (D₀).cocycle.Extension → ℂ} (hφ : φ ∈ W')
    (hinv : ∀ x : (σv).Extension, (ev).symm x ∈ (D₀).liftedLevel (.inl v) →
      ∀ g, φ (g * jv x) = φ g)
    (z : Subgroup.center (leviPreimage (BlockShape.singletons 2) σv))
    (hzd : ∀ i j : Fin 2, i < j → LocalField.residueNormalizedAbsoluteValue Fv
      ((kpTorusCoordinates σv z.val i : Fv) / (kpTorusCoordinates σv z.val j : Fv)) ≤ 1)
    (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c) (h : (D₀).cocycle.Extension)
    (h01 : (kpNumberFieldAdelicProjection D₀ h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10 : (kpNumberFieldAdelicProjection D₀ h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (hle : ‖finitePlaceCompletionRingEquiv v
        (kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ h :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
          kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ h :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ 1) :
    (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ (h * jv z.1.1)) =
      ((kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩ : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
          ⟨_, kpPowerCenterPreimage_le_borelPreimage D₀ c hz⟩ : ℂ)) *
        (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ h) := by
  classical
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  have hn0 := Nat.pos_of_neZero n
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hcent := kpNumberFieldAdelicProjection_ker_le_center D₀
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D₀).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D₀ hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D₀
  have hl := continuous_borelUnipotentSplitting hn0 hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ)
  -- The unramified local component `V₀(ω_v)` and Theorem I.4.3 at `v`.
  have hU1 := kpFinitePlaceUnramifiedRealization_of_isotypic (r := 1) hζ c hc ρ hJ s hs ε hε
    hOpen hcoeff σ hσ ω hωc hωε hωe v (hπ (.inl v)) hv hlev hsph W' hiso
  obtain ⟨Q, V, hQ, havg, hiso'⟩ := hU1
  have hD := WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
    hζ v c hc ρ hJ s hs hv
  have hKo := hD.compact_open
  let _ : TopologicalSpace (σv).Extension := (Dint).topology
  let N₀ : Subgroup (σv).Extension :=
    kpBorelRadical (Dint) (kpFinitePlace_natCast_ne_zero v) ⊓ (Dint).lift.range
  let _ : MeasurableSpace N₀ := borel N₀
  have hμex := exists_isProbabilityMeasure_kpBorelRadical_inf_lift_range σv (Dint)
    (kpFinitePlace_natCast_ne_zero v) hD
  obtain ⟨μN, hμN, hprob⟩ := hμex
  have hjN : ∀ a ∈ N₀, ∃ t : Fv, ‖t‖ ≤ 1 ∧
      jv a = U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)) := by
    intro a ha
    have hex := exists_norm_le_one_kpFinitePlaceAdelicEmbedding_eq_of_mem_lift_range hζ c hc ρ
      hJ s hs v hv ha.1 ha.2
    obtain ⟨t, ht, hL⟩ := hex
    exact ⟨t, ht, hL _ (U.isUnipotentLift _)⟩
  have hinv' : ∀ k ∈ (Dint).lift.range, ∀ x, φ (x * jv k) = φ x := fun k hk x =>
    hinv k ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff hζ v c hc ρ hJ s
      hs hv k).mpr hk) x
  have hV := borelWhittakerCoefficient_mul_eq_of_isRightTranslationIsotypic U
    (borelUnipotentSplitting hcent hpow hn0 hsurj).val hl
    (isCompatibleBorelLift_splitting U hn0 hcent hpow hsurj)
    (borelUnipotentSplitting_rational hn0 hcent hpow U hsurj) ψ hψ hψK
    (fun x hx y => (Subgroup.mem_center_iff.mp (hcent hx) y).symm) hn0
    (fun x hx => hpow x hx) v hψO V jv W' hW hiso' (Dint).lift.range hKo.2 hKo.1 N₀ μN hprob
    hjN z.1.1 _ (fun y hy ℓ => havg μN hμN hprob y hy z hzd ℓ) hφ hinv' h h01 h10 hle
  rw [hV]
  have h1 : (Q.centralCharacter z : ℂ) =
      (kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩ : ℂ) := by
    with_reducible exact congrArg Units.val (hQ z hz)
  rw [h1, kpBorelHalfModulus_eq_borelHalfModulus (v := v) hζ c hc ρ hJ s hs (Dint) z.val
    (kpPowerCenterPreimage_le_borelPreimage D₀ c hz)]

set_option maxHeartbeats 1600000 in
/-- **Torus equivariance at an unramified place, for both points in the region.** Under the
hypotheses of `borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified`, the
weak dominance of `z` may be replaced by the condition that `h j_v(z)`, like `h`, has diagonal
projection `P'` with `‖P'₀₀,v / P'₁₁,v‖_v ≤ 1`: then again
`W φ (h j_v(z)) = ^{w₀}ω(j_v z) δ_B^{1/2}(j_v z) W φ (h)`. -/
theorem borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified_of_norm_le_one
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hωc : letI := (D₀).adelicTopology; Continuous ω)
    (hωε : ∀ a : rootsOfUnity n K, ω ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ c a⟩ = ε a)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω)
    (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w))) (v : HeightOneSpectrum (𝓞 K))
    (hv : (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hlev : ∀ x : (σv).Extension, (ev).symm x ∈ (D₀).liftedLevel (.inl v) →
      ∀ hx : jv x ∈ kpPowerCenterPreimage D₀ c, ω ⟨_, hx⟩ = 1)
    (hsph : KPExceptionalSphericalAveragingStatement.{u})
    (U : letI := (D₀).adelicTopology; UnipotentLiftFamily (kpNumberFieldAdelicProjection D₀) σ)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    (hψO : ∀ y : Fv, ‖y‖ ≤ 1 → ψ (kpAdeleSingle (.inl v) y) = 1)
    (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hW : letI := (D₀).adelicTopology; W' ≤ continuousRationalInvariantFunctions σ)
    (hiso : IsKPFinitePlaceExceptionalIsotypic hζ c hc ρ hJ s hs ε hε ω v W')
    {φ : (D₀).cocycle.Extension → ℂ} (hφ : φ ∈ W')
    (hinv : ∀ x : (σv).Extension, (ev).symm x ∈ (D₀).liftedLevel (.inl v) →
      ∀ g, φ (g * jv x) = φ g)
    (z : Subgroup.center (leviPreimage (BlockShape.singletons 2) σv))
    (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c) (h : (D₀).cocycle.Extension)
    (h01 : (kpNumberFieldAdelicProjection D₀ h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10 : (kpNumberFieldAdelicProjection D₀ h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (hle : ‖finitePlaceCompletionRingEquiv v
        (kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ h :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
          kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ h :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ 1)
    (h01' : (kpNumberFieldAdelicProjection D₀ (h * jv z.1.1) :
      Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10' : (kpNumberFieldAdelicProjection D₀ (h * jv z.1.1) :
      Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (hle' : ‖finitePlaceCompletionRingEquiv v
        (kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ (h * jv z.1.1) :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
          kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ (h * jv z.1.1) :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ 1) :
    (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ (h * jv z.1.1)) =
      ((kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩ : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
          ⟨_, kpPowerCenterPreimage_le_borelPreimage D₀ c hz⟩ : ℂ)) *
        (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ h) := by
  classical
  by_cases hzd : ∀ i j : Fin 2, i < j → LocalField.residueNormalizedAbsoluteValue Fv
      ((kpTorusCoordinates σv z.val i : Fv) / (kpTorusCoordinates σv z.val j : Fv)) ≤ 1
  · exact borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified hζ c hc ρ hJ s
      hs σ hσ ε hε hOpen hcoeff ω hωc hωε hωe hπ v hv hlev hsph U ψ hψ hψK hψO W' hW hiso hφ hinv
      z hzd hz h h01 h10 hle
  -- Otherwise `z⁻¹` is weakly dominant, and the claim follows from the dominant case at
  -- `h j_v(z)` and `z⁻¹`.
  have hlt : 1 < LocalField.residueNormalizedAbsoluteValue Fv
      ((kpTorusCoordinates σv z.val 0 : Fv) / (kpTorusCoordinates σv z.val 1 : Fv)) := by
    by_contra hcon
    apply hzd
    intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      revert i j
      decide
    exact not_lt.mp hcon
  have hcoord : ∀ k, (kpTorusCoordinates σv (z⁻¹).val k : Fv) =
      (kpTorusCoordinates σv z.val k : Fv)⁻¹ := by
    intro k
    have hinvc : kpTorusCoordinates σv (z⁻¹).val = (kpTorusCoordinates σv z.val)⁻¹ :=
      map_inv (kpTorusCoordinates σv) z.val
    rw [hinvc]
    exact Units.val_inv_eq_inv_val _
  have hzd' : ∀ i j : Fin 2, i < j → LocalField.residueNormalizedAbsoluteValue Fv
      ((kpTorusCoordinates σv (z⁻¹).val i : Fv) / (kpTorusCoordinates σv (z⁻¹).val j : Fv)) ≤
        1 := by
    intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      revert i j
      decide
    rw [hcoord, hcoord, inv_div_inv, ← inv_div, map_inv₀]
    exact inv_le_one_of_one_le₀ hlt.le
  have heq : jv (z⁻¹).1.1 = (jv z.1.1)⁻¹ := map_inv jv z.1.1
  have hz' : jv (z⁻¹).1.1 ∈ kpPowerCenterPreimage D₀ c := by
    rw [heq]
    exact inv_mem hz
  have hU := borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified hζ c hc ρ hJ
    s hs σ hσ ε hε hOpen hcoeff ω hωc hωε hωe hπ v hv hlev hsph U ψ hψ hψK hψO W' hW hiso hφ hinv
    z⁻¹ hzd' hz' (h * jv z.1.1) h01' h10' hle'
  have hcancel : h * jv z.1.1 * jv (z⁻¹).1.1 = h := by
    rw [heq, mul_inv_cancel_right]
  have ha : (⟨_, hz'⟩ : kpPowerCenterPreimage D₀ c) = ⟨_, hz⟩⁻¹ := Subtype.ext heq
  have hb : (⟨_, kpPowerCenterPreimage_le_borelPreimage D₀ c hz'⟩ :
      borelPreimage (kpNumberFieldAdelicProjection D₀)) =
        ⟨_, kpPowerCenterPreimage_le_borelPreimage D₀ c hz⟩⁻¹ := Subtype.ext heq
  rw [hcancel, ha, hb, map_inv, map_inv] at hU
  rw [hU, ← mul_assoc, mul_mul_mul_comm, Units.mul_inv, Units.mul_inv, one_mul, one_mul]

end UnramifiedPlaceEquivariance

end Langlands.KazhdanPatterson
