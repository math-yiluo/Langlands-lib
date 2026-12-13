import Langlands.Covering.KazhdanPatterson.KPRankTwoTorusPlaceChain
import Langlands.Covering.KazhdanPatterson.KPRankTwoUnramifiedPlaceEquivariance
import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus
import Langlands.Covering.KazhdanPatterson.KPSectionAverageEulerFactorization
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension

/-! # Torus equivariance of the Whittaker coefficients of residues for the Hilbert-symbol cover -/

noncomputable section

universe u

namespace Langlands.KazhdanPatterson

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section LocalPowerTorus

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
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
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (NumberField.HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ

set_option hygiene false in
local notation "ev" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v 0 hc ρ hJ s hs

open scoped Classical in
/-- An element of the local cover at a finite place `v` lying over a diagonal matrix of `n`-th
powers is, through the cover equivalence at `v`, a central element `z` of the covered torus of
the local theory whose torus coordinates are `n`-th powers, and `j_v(z)` is its single-place
insertion into the adelic cover. -/
theorem exists_center_kpFinitePlaceAdelicEmbedding_eq_of_mem_localPowerTorus
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (v : HeightOneSpectrum (𝓞 K)) (y : ((D₀).localCocycle (.inl v)).Extension)
    (hy : y ∈ KPRankTwoWhittakerExtension.localPowerTorus D₀ (.inl v)) :
    ∃ (z : Subgroup.center (leviPreimage (BlockShape.singletons 2) σv)) (t : Fin 2 → Fvˣ),
      t ^ n = torusUnits σv z.val ∧ jv z.1.1 = (D₀).localEmbedding (.inl v) y := by
  obtain ⟨u, ⟨a, ha⟩, hu⟩ := hy
  have hP : y ∈ kpLocalPowerCenterPreimage D₀ 0 (.inl v) :=
    ⟨u, (KPRankTwoWhittakerExtension.mem_torusScalarPowerSubgroup_two_zero_iff u).mpr ⟨a, ha⟩, hu⟩
  have hT : y ∈ kpLocalTorusPreimage D₀ (.inl v) :=
    kpLocalPowerCenterPreimage_le_kpLocalTorusPreimage D₀ 0 (.inl v) hP
  have hL : ev y ∈ leviPreimage (BlockShape.singletons 2) σv :=
    (mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ 0 hc ρ hJ s hs v y).mp hT
  have hcent : (⟨ev y, hL⟩ : leviPreimage (BlockShape.singletons 2) σv) ∈ Subgroup.center _ := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : (ev).symm g.1 ∈ kpLocalTorusPreimage D₀ (.inl v) := by
      rw [mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ 0 hc ρ hJ s hs v,
        MulEquiv.apply_symm_apply]
      exact g.2
    have hcomm := WeilHilbertSymbol.commute_of_mem_kpLocalPowerCenterPreimage hζ 0 hc ρ hJ s hs
      hcoeff (.inl v) hP hg
    have h := congrArg (ev) hcomm.eq
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at h
    exact Subtype.ext h.symm
  refine ⟨⟨⟨ev y, hL⟩, hcent⟩, a, ?_, ?_⟩
  · have hproj : projection σv (ev y) = GeneralLinear.Iwasawa.diagonalUnits u := by
      change (ev y).right = _
      rw [WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right]
      exact hu.symm.trans (Units.ext rfl)
    rw [(torusUnits_eq_iff σv ⟨ev y, hL⟩ u).mpr hproj]
    exact ha
  · change (D₀).localEmbedding (.inl v) ((ev).symm (ev y)) = _
    rw [MulEquiv.symm_apply_apply]

end LocalPowerTorus

section GlobalEquivariance

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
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
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (NumberField.HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ

set_option hygiene false in
local notation "ev" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v 0 hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (σ : RationalGL K 2 →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K 2 γ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxHeartbeats 1600000 in
/-- **Torus equivariance of the Whittaker coefficients of an isotypic space of residues.** Let
`ω` be a continuous exceptional character of `H̃_{n,𝔸}` (for `c = 0`) equal to `ε` on the
coefficients, for the rank-two adelic cover `D₀` built with the Hilbert symbol. Let `W'` be a
space of continuous functions on the cover, left invariant under `σ`, isotypic of type `V₀(ω_v)`
at every finite place `v` (`IsKPFinitePlaceExceptionalIsotypic`), and let `φ ∈ W'` be genuine
for `ε` and of finite level. Let `S` be a finite set of finite places such that at every `v ∉ S`
the place is tame, `ω` and `φ` are invariant under the lifted level at `v`, and `ψ` is trivial on
the integers of `K_v`; assume Proposition I.4.3 of Kazhdan–Patterson
(`KPExceptionalSphericalAveragingStatement`). Then there are `C_v > 0`, equal to `1` off `S`,
such that `W φ (h₁) = ^{w₀}ω(d) δ_B^{1/2}(d) W φ (h₂)` for all covered torus elements `h₁`, `h₂`
with trivial archimedean projection, `d = h₁ h₂⁻¹ ∈ H̃_{n,𝔸}` and `|·₀₀/·₁₁|_v ≤ C_v` at every
finite place. -/
theorem exists_forall_borelWhittakerCoefficient_eq_mul_of_kpPowerCenter
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ 0 →* ℂˣ)
    (hωc : letI := (D₀).adelicTopology; Continuous ω)
    (hωε : ∀ a : rootsOfUnity n K, ω ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ 0 a⟩ = ε a)
    (hωe : IsKPAdelicExceptionalCharacter D₀ 0 ω)
    (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w)))
    (U : letI := (D₀).adelicTopology; UnipotentLiftFamily (kpNumberFieldAdelicProjection D₀) σ)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hW : letI := (D₀).adelicTopology; W' ≤ continuousRationalInvariantFunctions σ)
    (hiso : ∀ v, IsKPFinitePlaceExceptionalIsotypic hζ 0 hc ρ hJ s hs ε hε ω v W')
    {φ : (D₀).cocycle.Extension → ℂ} (hφ : φ ∈ W')
    (hφgen : ∀ a e, φ (e * inl _ a) = ε a * φ e)
    (hφlev : letI := (D₀).adelicTopology; HasFiniteLevel (kpNumberFieldAdelicProjection D₀) φ)
    (hsph : KPExceptionalSphericalAveragingStatement.{u})
    (S : Finset (Global.FinitePlace K))
    (hv : ∀ v ∉ S, (.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hlev : ∀ v ∉ S, ∀ x : (σv).Extension, (ev).symm x ∈ (D₀).liftedLevel (.inl v) →
      ∀ hx : jv x ∈ kpPowerCenterPreimage D₀ 0, ω ⟨_, hx⟩ = 1)
    (hψO : ∀ v ∉ S, ∀ y : Fv, ‖y‖ ≤ 1 → ψ (kpAdeleSingle (.inl v) y) = 1)
    (hinv : ∀ v ∉ S, ∀ x : (σv).Extension, (ev).symm x ∈ (D₀).liftedLevel (.inl v) →
      ∀ g, φ (g * jv x) = φ g) :
    ∃ C : Global.FinitePlace K → ℝ, (∀ v, 0 < C v) ∧ (∀ v ∉ S, C v = 1) ∧
      ∀ (h₁ h₂ : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D₀),
        AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D₀ h₁.val) = 1 →
        AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D₀ h₂.val) = 1 →
        ∀ hd : (h₁ * h₂⁻¹).val ∈ kpPowerCenterPreimage D₀ 0,
        (∀ v, kpRankTwoFiniteRootNorm D₀ h₁ v ≤ C v ∧ kpRankTwoFiniteRootNorm D₀ h₂ v ≤ C v) →
        (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ h₁.val) =
          ((kpEisensteinWeylCharacter D₀ 0 σ hσ Fin.revPerm ω ⟨_, hd⟩ : ℂ) *
            (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
              ⟨_, kpPowerCenterPreimage_le_borelPreimage D₀ 0 hd⟩ : ℂ)) *
            (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ h₂.val) := by
  classical
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  -- The character `χ = ^{w₀}ω · δ_B^{1/2}` of `H̃_{n,𝔸}`.
  let ωw := kpEisensteinWeylCharacter D₀ 0 σ hσ Fin.revPerm ω
  let δ' : kpPowerCenterPreimage D₀ 0 →* ℂˣ :=
    (borelHalfModulus (kpNumberFieldAdelicProjection D₀)).comp
      (Subgroup.inclusion (kpPowerCenterPreimage_le_borelPreimage D₀ 0))
  let χ : kpPowerCenterPreimage D₀ 0 →* ℂˣ := ωw * δ'
  have hconj : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm)) ω ωw :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ 0 σ hσ Fin.revPerm ω ωw).mpr rfl
  set x := σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm) with hx
  have hmem : ∀ m : kpPowerCenterPreimage D₀ 0, x⁻¹ * m * x ∈ kpPowerCenterPreimage D₀ 0 :=
    fun m => (Subgroup.mem_normalizer_iff''.mp hconj.1 m).mp m.2
  have hωw : ∀ m, ωw m = ω ⟨_, hmem m⟩ := fun m => hconj.apply_eq rfl
  have hcontωw : Continuous ωw := by
    have h : (ωw : kpPowerCenterPreimage D₀ 0 → ℂˣ) = fun m => ω ⟨_, hmem m⟩ := funext hωw
    rw [h]
    exact hωc.comp (Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
  have hcontδ := continuous_borelHalfModulus_of_le_borelTorusPreimage
    (kpNumberFieldAdelicProjection_continuous D₀ hOpen hπ)
    (kpPowerCenterPreimage_le_borelTorusPreimage D₀ 0) (kpPowerCenterPreimage_le_borelPreimage D₀ 0)
  have hχc : Continuous χ := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous fun m => ((ωw m : ℂˣ) : ℂ) * ((δ' m : ℂˣ) : ℂ)
    exact (Units.continuous_val.comp hcontωw).mul hcontδ
  have hinl : ∀ a : rootsOfUnity n K, ∀ e : (D₀).cocycle.Extension, e * inl _ a = inl _ a * e := by
    intro a e
    rw [NormalizedTwoCocycle.Extension.mul_inl]
    rfl
  have hχε : ∀ a, χ ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ 0 a⟩ = ε a := by
    intro a
    have h1 : ωw ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ 0 a⟩ = ε a := by
      rw [hωw, ← hωε a]
      congr 1
      apply Subtype.ext
      change x⁻¹ * inl _ a * x = inl _ a
      rw [mul_assoc, ← hinl a x, inv_mul_cancel_left]
    have h2 : δ' ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ 0 a⟩ = 1 :=
      borelHalfModulus_eq_one_of_map_eq_rational _ 1 (by
        rw [kpNumberFieldAdelicProjection_inl, map_one, map_one])
    change ωw _ * δ' _ = _
    rw [h1, h2, mul_one]
  -- The Whittaker coefficient of `φ` is genuine and of finite level.
  have hn0 := Nat.pos_of_neZero n
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hcent := kpNumberFieldAdelicProjection_ker_le_center D₀
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D₀).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D₀ hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D₀
  have hl := continuous_borelUnipotentSplitting hn0 hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ)
  have hgen : ∀ a e, borelWhittakerCoefficient U ψ φ (e * inl _ a) =
      ε a * borelWhittakerCoefficient U ψ φ e := by
    intro a e
    rw [← borelWhittakerCoefficient_mul_right U ψ φ (inl _ a) e]
    have hfun : (fun y => φ (y * inl _ a)) = ((ε a : ℂ) • φ) := by
      funext y
      rw [hφgen, Pi.smul_apply, smul_eq_mul]
    rw [hfun, borelWhittakerCoefficient_smul U (borelUnipotentSplitting hcent hpow hn0 hsurj).val hl
      (isCompatibleBorelLift_splitting U hn0 hcent hpow hsurj)
      (borelUnipotentSplitting_rational hn0 hcent hpow U hsurj) ψ hψ hψK (hW hφ), Pi.smul_apply,
      smul_eq_mul]
  have hlevφ := (D₀).exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel hφlev
  obtain ⟨T₀, hT₀⟩ := hlevφ
  have hlevχ := exists_finset_character_eq_one_on_liftedLevelAway D₀ χ hχc
  obtain ⟨T₁, hT₁⟩ := hlevχ
  have hmono : ∀ {A B : Set (KTheory.NumberFieldPlace K)}, A ⊆ B →
      ∀ y ∈ (D₀).liftedLevelAway B, y ∈ (D₀).liftedLevelAway A := by
    intro A B hAB y hy
    obtain ⟨b, hb, h1, rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hy
    exact (D₀).mem_liftedLevelAway_iff.mpr ⟨b, hb, fun i hi => h1 i (hAB hi), rfl⟩
  have hWlev : ∀ y ∈ (D₀).liftedLevelAway ((T₀ ∪ T₁ : Finset _) : Set (KTheory.NumberFieldPlace K)),
      ∀ e, borelWhittakerCoefficient U ψ φ (e * y) = borelWhittakerCoefficient U ψ φ e := by
    intro y hy e
    rw [← borelWhittakerCoefficient_mul_right U ψ φ y e]
    congr 1
    funext e'
    exact hT₀ y (hmono (Finset.coe_subset.mpr Finset.subset_union_left) y hy) e'
  have hχlev : ∀ m : kpPowerCenterPreimage D₀ 0, (m : (D₀).cocycle.Extension) ∈
      (D₀).liftedLevelAway ((T₀ ∪ T₁ : Finset _) : Set (KTheory.NumberFieldPlace K)) → χ m = 1 :=
    fun m hm => hT₁ m (hmono (Finset.coe_subset.mpr Finset.subset_union_right) _ hm)
  -- The constants at the places of `S`, from the equivariance at a single place.
  have hK := fun v : Global.FinitePlace K =>
    exists_pos_borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding hζ 0 hc ρ hJ s hs σ hσ
      ε hε hOpen hcoeff ω hωc hωε hωe hπ v U ψ hψ hψK W' hW (hiso v) hφ
  choose c₀ hc₀pos hc₀ using hK
  let C : Global.FinitePlace K → ℝ := fun v => if v ∈ S then c₀ v else 1
  have hloc : ∀ (v : Global.FinitePlace K) (y : ((D₀).localCocycle (.inl v)).Extension)
      (hy : y ∈ KPRankTwoWhittakerExtension.localPowerTorus D₀ (.inl v))
      (g : (D₀).cocycle.Extension)
      (hg : g ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D₀)
      (hg' : g * (D₀).localEmbedding (.inl v) y ∈
        kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D₀),
      kpRankTwoFiniteRootNorm D₀ ⟨g, hg⟩ v ≤ C v →
      kpRankTwoFiniteRootNorm D₀ ⟨_, hg'⟩ v ≤ C v →
      borelWhittakerCoefficient U ψ φ (g * (D₀).localEmbedding (.inl v) y) =
        χ ⟨_, KPRankTwoWhittakerExtension.localEmbedding_mem_kpPowerCenterPreimage D₀ (.inl v) y
          hy⟩ * borelWhittakerCoefficient U ψ φ g := by
    intro v y hy g hg hg' hr hr'
    have hzex := exists_center_kpFinitePlaceAdelicEmbedding_eq_of_mem_localPowerTorus hζ hc ρ hJ s
      hs hcoeff v y hy
    obtain ⟨z, t, hzt, hjz⟩ := hzex
    have hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ 0 := by
      rw [hjz]
      exact KPRankTwoWhittakerExtension.localEmbedding_mem_kpPowerCenterPreimage D₀ (.inl v) y hy
    have hgz : g * jv z.1.1 ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D₀ := by
      rw [hjz]
      exact hg'
    have h01 := kpNumberFieldAdelicProjection_apply_eq_zero_of_ne D₀ ⟨g, hg⟩
      (i := 0) (j := 1) (by decide)
    have h10 := kpNumberFieldAdelicProjection_apply_eq_zero_of_ne D₀ ⟨g, hg⟩
      (i := 1) (j := 0) (by decide)
    have h01' := kpNumberFieldAdelicProjection_apply_eq_zero_of_ne D₀ ⟨_, hgz⟩
      (i := 0) (j := 1) (by decide)
    have h10' := kpNumberFieldAdelicProjection_apply_eq_zero_of_ne D₀ ⟨_, hgz⟩
      (i := 1) (j := 0) (by decide)
    have hn := norm_kpAdeleEval_div_eq_kpRankTwoFiniteRootNorm D₀ ⟨g, hg⟩ v
    have hn' := norm_kpAdeleEval_div_eq_kpRankTwoFiniteRootNorm D₀ ⟨_, hgz⟩ v
    have hr'' : kpRankTwoFiniteRootNorm D₀ ⟨_, hgz⟩ v ≤ C v := by
      have he : (⟨_, hgz⟩ : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D₀) = ⟨_, hg'⟩ :=
        Subtype.ext (congrArg (g * ·) hjz)
      rw [he]
      exact hr'
    have hm : (⟨_, KPRankTwoWhittakerExtension.localEmbedding_mem_kpPowerCenterPreimage D₀ (.inl v)
        y hy⟩ : kpPowerCenterPreimage D₀ 0) = ⟨_, hz⟩ := Subtype.ext hjz.symm
    rw [hm, ← hjz]
    by_cases hvS : v ∈ S
    · have hCv : C v = c₀ v := by simp [C, hvS]
      rw [hCv] at hr hr''
      have key := hc₀ v z t hzt hz g h01 h10 (hn.trans_le hr) (hn'.trans_le hr'')
      rw [key]
      rfl
    · have hCv : C v = 1 := by simp [C, hvS]
      rw [hCv] at hr hr''
      have key := borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified_of_norm_le_one
        hζ 0 hc ρ hJ s hs σ hσ ε hε hOpen hcoeff ω hωc hωε hωe hπ v (hv v hvS) (hlev v hvS) hsph U
        ψ hψ hψK (hψO v hvS) W' hW (hiso v) hφ (hinv v hvS) z hz g h01 h10 (hn.trans_le hr) h01'
        h10' (hn'.trans_le hr'')
      rw [key]
      rfl
  refine ⟨C, fun v => ?_, fun v hv => by simp [C, hv], ?_⟩
  · by_cases hvS : v ∈ S
    · rw [show C v = c₀ v by simp [C, hvS]]
      exact hc₀pos v
    · rw [show C v = 1 by simp [C, hvS]]
      exact one_pos
  intro h₁ h₂ hf₁ hf₂ hd hreg
  have hcomm := kpPowerCenterPreimage_commute_of_hcoeff hζ 0 hc ρ hJ s hs hcoeff
  have hchain := apply_eq_mul_apply_of_forall_localPowerTorus D₀ hcomm
    (borelWhittakerCoefficient U ψ φ) χ ε hχε hgen C hloc (T₀ ∪ T₁) hWlev hχlev h₁ h₂ hf₁ hf₂ hd
    hreg
  rw [hchain]
  rfl

end GlobalEquivariance

end Langlands.KazhdanPatterson
