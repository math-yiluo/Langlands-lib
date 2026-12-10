import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaPartA
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalData
import Langlands.Covering.KazhdanPatterson.CoverRingEquivTransport
import Langlands.Covering.KazhdanPatterson.KPStarCharacterExistence
import Langlands.Covering.KazhdanPatterson.KPTameExceptionalRealization

/-! # Irreducible realizations of the exceptional local components

At a finite place `v` of a number field, the local component of an exceptional character `ω` of
the adelic cover of `GL_{r+1}` built with the Hilbert symbol of Kazhdan and Patterson has an
irreducible realization (`KPFinitePlaceIrreducibleRealization`): principal series inducing data
with central character the local component `ω_v = ω ∘ j_v` (`kpFinitePlaceLocalComponent`)
whose standard longest-element intertwining integral has an
irreducible image. This is Theorem I.2.9 of Kazhdan and Patterson, *Metaplectic forms* (1984),
applied at such inducing data. Two general lemmas go into it: a group topology for which the
projection of an extension is a local homeomorphism is the topology of local splitting data
(`LocalSplitData.exists_topology_eq`), and every continuous character of the centre of the
covered torus that is `ε` on the coefficients is the central character of some inducing data
(`KPPrincipalSeriesCharacter.exists_centralCharacter_eq`).
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.KazhdanPatterson

open Filter Set
open scoped _root_.Topology

section PrincipalSeriesData

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- A continuous character of the centre of the covered torus that agrees with `ε` on the
coefficients is the central character of genuine principal series inducing data: extend it from
the open centre to a maximal commutative subgroup of the covered torus. -/
theorem KPPrincipalSeriesCharacter.exists_centralCharacter_eq
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (χ : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ)
    (hχc : letI := D.topology; Continuous χ)
    (hχε : ∀ a, χ ⟨_, leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a⟩ =
      ε.val a) :
    ∃ P : KPPrincipalSeriesCharacter σ D ε, P.centralCharacter = χ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hZopen : IsOpen ((Subgroup.center M : Subgroup M) : Set M) := by
    have : (Subgroup.center M).FiniteIndex := hN.isSpecialPair.finiteIndex
    refine (Subgroup.center M).isOpen_of_isClosed_of_finiteIndex ?_
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  obtain ⟨S, -, -, hScomm, hSmax⟩ := exists_maximal_commutative_between (⊤ : Subgroup M) ⊥
    bot_le (fun x hx y hy => by
      rw [Subgroup.mem_bot] at hx hy
      rw [hx, hy])
  have hmax : GroupTheory.IsMaximalCommutative S :=
    ⟨⟨⟨fun a b => Subtype.ext (hScomm _ a.2 _ b.2)⟩⟩, fun S' hS' hle =>
      hSmax S' hle le_top fun x hx y hy =>
        congrArg Subtype.val (hS'.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)⟩
  obtain ⟨ω, hωc, hω⟩ := exists_extension_isOpen_ker hmax.center_le hmax.isMulCommutative hZopen χ
    (isOpen_ker_of_continuous_complex_character _ hχc)
  refine ⟨⟨S, hmax, ω, hωc, fun a => ?_⟩, hω⟩
  rw [← hχε a, ← hω]
  rfl

end PrincipalSeriesData

section Realization

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)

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

/-- **The local component `ω_v` of a character `ω` of `kpPowerCenterPreimage D₀ c`** at a finite
place `v`: the character `z ↦ ω (j_v z)` of the centre of the covered torus of the local cover,
where `j_v` is the local embedding into the adelic cover. -/
def kpFinitePlaceLocalComponent
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv) →* ℂˣ :=
  ω.comp
    { toFun := fun z => ⟨jv z.1.1,
        kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff v z⟩
      map_one' := Subtype.ext (map_one jv)
      map_mul' := fun z w => Subtype.ext (map_mul jv z.1.1 w.1.1) }

/-- The value of the local component `ω_v` at `z` is `ω (j_v z)`. -/
theorem kpFinitePlaceLocalComponent_apply
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
    (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv))
    (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c) :
    kpFinitePlaceLocalComponent hζ c hc ρ hJ s hs hcoeff ω v z = ω ⟨jv z.1.1, hz⟩ :=
  rfl

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxHeartbeats 400000 in
/-- **Irreducible realizations of the exceptional local components.** Let `ω` be a continuous
exceptional character of `kpPowerCenterPreimage D₀ c` equal to `ε` on the coefficients, for the
adelic cover `D₀` built with the Hilbert symbol of Kazhdan and Patterson. At a finite place `v`
where the projection of the local cover is a local homeomorphism, `V₀(ω_v)` has an irreducible
realization (`KPFinitePlaceIrreducibleRealization`): Theorem I.2.9 of Kazhdan and Patterson
applied to inducing data whose central character is `ω ∘ j_v`. -/
theorem kpFinitePlaceIrreducibleRealization_of_exceptional
    [CompactSpace (AdeleQuotient K)]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hωc : letI := (D₀).adelicTopology; Continuous ω)
    (hωε : ∀ a : rootsOfUnity n K, ω ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ c a⟩ = ε a)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω) (v : HeightOneSpectrum (𝓞 K))
    (hπv : IsLocalHomeomorph (projection ((D₀).localCocycle (.inl v)))) :
    KPFinitePlaceIrreducibleRealization hζ c hc ρ hJ s hs ε hε ω v := by
  classical
  have hζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have hn : ((n : ℕ) : Fv) ≠ 0 := kpFinitePlace_natCast_ne_zero v
  have hA : ∀ a : rootsOfUnity n Fv, a ^ n = 1 := kpFinitePlace_rootsOfUnity_pow v
  have hσv : ∀ t u : Fin (r + 1) → Fvˣ,
      σv (diagonalUnits t, diagonalUnits u) = torusPairing Hv c t u :=
    kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  -- Splitting data for the local cover whose topology makes `ev` a homeomorphism.
  obtain ⟨D', hD'⟩ := @LocalSplitData.exists_topology_eq _ (GeneralLinear (r + 1) Fv) _ _ _
    (LocalFieldTopology.generalLinear_nonarchimedean Fv (r + 1))
    (projection ((D₀).localCocycle (.inl v))) inferInstance inferInstance hπv
  have hΦ : ∀ x, projection ((D₀).localCocycle (.inl v)) ((ev).symm x) =
      (ContinuousMulEquiv.refl (GeneralLinear (r + 1) Fv)) (projection σv x) := fun x => by
    have h := WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs ((ev).symm x)
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  let Dv : LocalSplitData (projection σv) := LocalSplitData.comap (ev).symm
    (ContinuousMulEquiv.refl (GeneralLinear (r + 1) Fv)) hΦ D'
  have hΦc : @Continuous _ _ Dv.topology _ (ev).symm := by
    have h := LocalSplitData.continuous_comap (ev).symm
      (ContinuousMulEquiv.refl (GeneralLinear (r + 1) Fv)) hΦ D'
    rw [hD'] at h
    exact h
  have hΦc' : @Continuous _ _ _ Dv.topology ev := by
    have h := LocalSplitData.continuous_comap_symm (ev).symm
      (ContinuousMulEquiv.refl (GeneralLinear (r + 1) Fv)) hΦ D'
    rw [hD'] at h
    exact h
  have hhomeo : @IsHomeomorph _ _ _ Dv.topology ev := by
    let := Dv.topology
    exact (Homeomorph.mk (ev).toEquiv hΦc' hΦc).isHomeomorph
  -- The character `ω ∘ j_v` of the centre of the covered torus.
  let M := leviPreimage (BlockShape.singletons (r + 1)) σv
  have hmem : ∀ z : Subgroup.center M, jv z.1.1 ∈ kpPowerCenterPreimage D₀ c :=
    kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff v
  let χ : Subgroup.center M →* ℂˣ := kpFinitePlaceLocalComponent hζ c hc ρ hJ s hs hcoeff ω v
  have hχapp : ∀ z, χ z = ω ⟨jv z.1.1, hmem z⟩ := fun z => rfl
  have hχc : letI := Dv.topology; Continuous χ := by
    let := Dv.topology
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
  obtain ⟨P, hP⟩ := KPPrincipalSeriesCharacter.exists_centralCharacter_eq σv Dv hn
    (kpFinitePlaceCoefficientCharacter hζ v ε hε) χ hχc hχε
  have hcentral : ∀ (z : Subgroup.center M) (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c),
      P.centralCharacter z = ω ⟨_, hz⟩ := fun z hz =>
    (DFunLike.congr_fun hP z).trans (hχapp z)
  -- `P.centralCharacter` is exceptional; Theorem I.2.9 then gives the irreducible image.
  have hexc := kpExceptionalLocalComponent K n hζ (r + 1) c hc ρ J hJ s hs hcoeff ω hωe v
    P.centralCharacter hcentral hσv
  obtain ⟨g, hg⟩ := NormalizedTwoCocycle.Extension.projection_surjective σv
    (GeneralLinear.permutation (r + 1) Fv Fin.revPerm)
  obtain ⟨μ, hμ⟩ := exists_kpIntertwiningHaarMeasure σv Dv hn g
  have himg : KPExceptionalImageAtCover σv Hv c hn hA hσv :=
    kpExceptionalImage Fv (r + 1) n hζv hn Hv (Or.inr (by
      unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
      with_reducible_and_instances rfl)) c (hc (.inl v))
      (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) (Nat.succ_pos r) hσv
  obtain ⟨⟨I, hI⟩, h⟩ := himg Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε) P hexc g hg μ hμ
  refine ⟨Dv, hhomeo, P, hcentral, g, hg, ?_⟩
  intro _
  have hirr := (h I hI).1.1
  refine ⟨μ, ?_, ?_⟩
  · with_reducible_and_instances exact hμ
  · with_reducible exact ⟨I, hI, hirr⟩

section PartA

open _root_.MeasureTheory Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
  Langlands.Automorphic Langlands.Analysis.Meromorphic
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped Manifold

/-- **Part (a) of Theorem II.2.5 of Kazhdan and Patterson, given the two global inputs.** Assume
`KPThetaFiniteComponentProperties` and `KPExceptionalResidueProperties` for the adelic cover
`D₀` with the Hilbert symbol of Kazhdan and Patterson. Let `ω` be an exceptional character as in
`KPThetaWhittakerCriteriaProperties`, and let `θ` be a residue of the continued Eisenstein
series on `𝓕₀(ω)`. If the Whittaker functionals on `V₀(ω_v)` form a nonzero space at every finite
place with `|n|_v = 1`, then for every nontrivial continuous character `ψ` of `𝔸_K` trivial on
`K` some `f₀ ∈ 𝓕₀(ω)` has a Whittaker coefficient of `θ f₀` that is not identically zero. The
irreducible realizations required by
`exists_borelWhittakerCoefficient_ne_zero_of_irreducibleRealization` come from
`kpFinitePlaceIrreducibleRealization_of_exceptional`. -/
theorem exists_borelWhittakerCoefficient_ne_zero_of_exceptional
    [CompactSpace (AdeleQuotient K)]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hfin : KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hres : KPExceptionalResidueProperties D₀ c hOpen hπ hA σ hσ ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) (hl : IsKPEisensteinExponent D₀ c ω l)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω)
    (χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K)
    (hχ : ∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ)
    (hΛ : ∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
    (U : Set (Fin (r + 1) → ℂ))
    (hEis : ∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
        Eis ν f = kpEisensteinSeries D₀ σ (F ν))
    (hmero : ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω, ∀ g : (D₀).cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U)
    (θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
    (hθ : IsKPExceptionalResidue D₀ (kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    (hWh : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·))
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1) :
    ∃ f₀ ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω,
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (θ f₀)) ≠ 0 :=
  exists_borelWhittakerCoefficient_ne_zero_of_irreducibleRealization
    (hζ := hζ) (c := c) (hc := hc) (ρ := ρ) (hJ := hJ) (s := s) (hs := hs) (ε := ε) (hε := hε)
    (hOpen := hOpen) (hπ := hπ) (σ := σ) (hσ := hσ) (hA := hA) (hfin := hfin) (hres := hres)
    (ω := ω) (l := l) (hω := hω) (hl := hl) (hωe := hωe) (χ := χ) (hχ := hχ) (Λ := Λ) (hΛ := hΛ)
    (Eis := Eis) (U := U) (hEis := hEis) (hmero := hmero) (θ := θ) (hθ := hθ) (hWh := hWh)
    (ψ := ψ) (hψc := hψc) (hψK := hψK) (hψ1 := hψ1)
    (hreal := fun v _ => kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε
      hOpen hcoeff ω hω.1 hω.2.1 hωe v (hπ (.inl v)))

end PartA

end Realization

end Langlands.KazhdanPatterson
