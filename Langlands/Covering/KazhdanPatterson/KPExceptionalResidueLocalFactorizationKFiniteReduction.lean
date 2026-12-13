import Langlands.Covering.KazhdanPatterson.KPPlaceSplitKFinite
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteStatement
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Analysis.Meromorphic.ScalarIdentity

/-! # Local factorization on compact-finite sections from the global kernel and continuation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Global

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "L" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

/-- Linearity on the regular domain when only compact-finite sections have continuations. -/
theorem kpLongIntertwining_add_smul_kFinite [Finite A]
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ}
    {V : Set (Fin r → ℂ)}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    {f f' : E → ℂ} (hf : f ∈ S) (hf' : f' ∈ S) (a b : ℂ) (g : E) {ν : Fin r → ℂ}
    (hν : ν ∈ V) :
    Iw ν (a • f + b • f') g = a * Iw ν f g + b * Iw ν f' g := by
  have hsum : a • f + b • f' ∈ S := Submodule.add_mem _ (Submodule.smul_mem _ a hf)
    (Submodule.smul_mem _ b hf')
  have h₂ : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => a * Iw ν f g + b * Iw ν f' g) V := by
    have h := ((hmero f hf g).mul_const a).add_sameDomain ((hmero f' hf' g).mul_const b)
    convert h using 1
    funext ν'
    simp only [Pi.add_apply]
    ring
  refine (hmero _ hsum g).eq_of_eqOn_isOpen h₂ (isOpen_setOf_isKPEisensteinDominant l)
    (nonempty_setOf_isKPEisensteinDominant l)
    (fun ν' hν' _ _ => ?_) ν hν hν
  let _ := D.adelicTopology
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hH : borelHeightCharacter (fun i => ν' (Fin.rev i)) t ≠ 0 := by
    rw [borelHeightCharacter_eq_exp_sum]
    exact Complex.exp_ne_zero _
  have hint : ∀ {f₀ : E → ℂ}, f₀ ∈ S →
      letI : MeasurableSpace (Adeles K) := borel (Adeles K)
      Integrable (borelIntertwiningIntegrand L Fin.revPerm (flatBorelFamily p f₀ ν') g)
        (Measure.pi fun _ => μ) := fun {f₀} hf₀ =>
    (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl hf₀.1
      (isFlatBorelFamily_flatBorelFamily _ f₀) hν' g).1 Fin.revPerm
  have h1 := hchamber ν' hν' _ hsum g t ht
  rw [flatBorelFamily_add_smul, borelIntertwiningIntegral_add_smul L μ _ (hint hf) (hint hf'),
    hchamber ν' hν' f hf g t ht, hchamber ν' hν' f' hf' g t ht] at h1
  apply mul_left_cancel₀ hH
  rw [← h1]
  ring

/-- The transformation law of regular values passes to the normalized limit. -/
private theorem longLimit_law_kFinite {Λ : Fin r → Fin r → ℂ → ℂ}
    (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ)
    {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {V : Set (Fin r → ℂ)} (hd : Dense V)
    {Ĩ : (E → ℂ) → E → ℂ} (hres : IsKPExceptionalResidue D S Λ Iw V Ĩ)
    {ω₁ : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ} (hf : f ∈ S)
    (hval : ∀ ν ∈ V, Iw ν f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω₁) :
    letI := D.adelicTopology
    IsBorelInducedLaw p L (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c)
      ω₁ (Ĩ f) := by
  let _ := D.adelicTopology
  have := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ hd
  have h : ∀ (x y : E) (a : ℂ), (∀ ν ∈ V, Iw ν f x = a * Iw ν f y) → Ĩ f x = a * Ĩ f y := by
    intro x y a ha
    refine tendsto_nhds_unique (hres f hf x) (((hres f hf y).const_mul a).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [ha ν hν.1]
    ring
  refine ⟨fun m e => h _ _ _ (fun ν hν => (hval ν hν).1.2.2.2.1 m e), fun hab x e => ?_⟩
  exact (h _ e 1 (fun ν hν => ((hval ν hν).1.2.2.2.2 hab x e).trans (one_mul _).symm)).trans
    (one_mul _)

set_option maxHeartbeats 600000 in
/-- The two global hypotheses give a linear map with the residue kernel and the long Weyl
transformation law. It commutes with translations that remain in the section space. -/
theorem exists_longMap_kFinite [CompactSpace (AdeleQuotient K)] [Finite A]
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ}
    (hK : KPExceptionalGlobalKernelKFiniteProperties D c hOpen hπ hA σ hσ ε μ)
    (hC : KPEisensteinContinuationKFiniteProperties D c hOpen hπ hA σ hσ ε μ)
    {l : Fin r → ℝ} (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {U : Set (Fin r → ℂ)}
    (hE : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F, IsFlatBorelFamily p f F → Eis ν f = kpEisensteinSeries D σ (F ν))
    (hm : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    {θ : (E → ℂ) → E → ℂ} (hθ : IsKPExceptionalResidue D S Λ Eis U θ) :
    ∃ Ĩ : (E → ℂ) → E → ℂ,
      (∀ f ∈ S, ∀ f' ∈ S, ∀ a b : ℂ, Ĩ (a • f + b • f') = a • Ĩ f + b • Ĩ f') ∧
      ∀ f ∈ S, (letI := D.adelicTopology
        IsBorelInducedLaw p L (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c)
          (kpEisensteinWeylCharacter D c σ hσ Fin.revPerm ω) (Ĩ f)) ∧
        (∀ h : E, Whittaker.rightTranslation ℂ E h f ∈ S →
          Ĩ (Whittaker.rightTranslation ℂ E h f) = Whittaker.rightTranslation ℂ E h (Ĩ f)) ∧
        (θ f = 0 ↔ Ĩ f = 0) := by
  let _ := D.adelicTopology
  obtain ⟨_, M, V, hcont⟩ := hC
  obtain ⟨hch, hmer, hval⟩ := hcont ω l hω hl
  let Iw := M Fin.revPerm ω
  have hmem := fun {f : E → ℂ} => mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ (ω := ω) (f := f)
  have hch' : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ F, IsFlatBorelFamily p f F → ∀ g t, IsBorelIwasawaDiagonal (p g) t →
        borelIntertwiningIntegral L μ Fin.revPerm (F ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g := by
    intro ν hν f hf F hF g t ht
    simpa only [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply, Iw] using
      (hch ν hν f ((hmem (f := _)).mp hf) F hF).2 Fin.revPerm g t ht
  have hI : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) (V ω) :=
    fun f hf g => (hmer f ((hmem (f := _)).mp hf) g).2 Fin.revPerm
  have hU := hm 0 (Submodule.zero_mem _) 1
  have hV := hI 0 (Submodule.zero_mem _) 1
  have ho := hU.1.inter hV.1
  have hd := hU.2.1.inter_of_isOpen_left hV.2.1 hU.1
  have hI' := fun f hf g => (hI f hf g).restrict_domain ho hd Set.inter_subset_right
  have hker := hK ω l hω hl hexc χ hχ Λ hΛ Eis Iw (U ∩ V ω)
    (fun ν hν f hf F hF => ⟨hE ν hν f ((hmem (f := _)).mpr hf) F hF, hch' ν hν f ((hmem (f := _)).mpr hf) F hF⟩)
    (fun f hf g => ⟨(hm f ((hmem (f := _)).mpr hf) g).restrict_domain ho hd Set.inter_subset_left,
      hI' f ((hmem (f := _)).mpr hf) g⟩)
  obtain ⟨Ĩ, hr⟩ := hker.1
  have hr' : IsKPExceptionalResidue D S Λ Iw (U ∩ V ω) Ĩ := fun f hf => hr f ((hmem (f := _)).mp hf)
  have hcomp := hker.2 θ Ĩ (fun f hf g => (hθ f ((hmem (f := _)).mpr hf) g).mono_left
    (nhdsWithin_mono _ fun _ hν => ⟨hν.1.1, hν.2⟩)) hr
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  refine ⟨Ĩ, fun f hf f' hf' a b => ?_, fun f hf => ⟨?_, fun h hh =>
    (hcomp f ((hmem (f := _)).mp hf)).2.1 h ((hmem (f := _)).mp hh), (hcomp f ((hmem (f := _)).mp hf)).2.2⟩⟩
  · exact hr'.add_smul_of_linear D hΛm hd hf hf'
      (fun a b => Submodule.add_mem _ (Submodule.smul_mem _ a hf) (Submodule.smul_mem _ b hf'))
      (fun a b g _ hν => kpLongIntertwining_add_smul_kFinite D c hOpen hπ hA σ hσ ω hμ hω hl
        (fun ν hν f hf => hch' ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f))
        hI' hf hf' a b g hν) a b
  · have hconj := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ Fin.revPerm ω _).mpr rfl
    exact longLimit_law_kFinite D c hOpen hπ hA σ hσ ω hΛm hd hr' hf
      (fun ν hν => ((hval Fin.revPerm _ hconj f ((hmem (f := _)).mp hf)).1 ν hν.2).1)

end Global

/-- Cancellation of the matching modulus factors when `a b = 1` and `c = d`. -/
private theorem mul_mul_mul_eq_of_mul_eq_one {a b c d x y : ℂ} (hab : a * b = 1) (hcd : c = d)
    (hx : x = c * b * y) : a * x = d * y := by
  rw [hx, ← hcd]
  linear_combination (c * y) * hab

section FinitePlace

open scoped Classical

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "hA₀" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)

set_option hygiene false in
local notation "S" => kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA₀ hσ ω

set_option maxHeartbeats 800000 in
/-- The transformation and translation laws force vanishing on the image of the local kernel. -/
theorem longMap_eq_zero_kFinite
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D₀ c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D₀ c ω)
    {Ĩ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ}
    (hlin : ∀ f ∈ S, ∀ f' ∈ S, ∀ a b : ℂ, Ĩ (a • f + b • f') = a • Ĩ f + b • Ĩ f')
    (hLaw : ∀ f ∈ S, letI := (D₀).adelicTopology
      IsBorelInducedLaw (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA₀ hσ)
        (kpPowerCenterPreimage D₀ c) (kpPowerCenterPreimage_le_borelPreimage D₀ c)
        (kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω) (Ĩ f))
    (hequiv : ∀ f ∈ S, ∀ h : (D₀).cocycle.Extension, Whittaker.rightTranslation ℂ _ h f ∈ S →
      Ĩ (Whittaker.rightTranslation ℂ _ h f) = Whittaker.rightTranslation ℂ _ h (Ĩ f))
    (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection σv))
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {g : (σv).Extension} (hg : projection σv g = GeneralLinear.permutation r Fv Fin.revPerm)
    {μ : @Measure (kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g)
      (kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g)}
    (hμ : letI := Dv.topology
      letI := kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g
      μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I)
    {T : (letI := Dv.topology; (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj) →ₗ[ℂ]
      ((D₀).cocycle.Extension → ℂ)}
    (hT : letI := Dv.topology
      T ∈ rightTranslationIntertwiners
        (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation jv S)
    {x : letI := Dv.topology; (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj}
    (hx : I x = 0) : Ĩ (T x) = 0 := by
  by_cases hr : r = 0
  · have hzero : Ĩ 0 = 0 := by
      have h := hlin 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) 0 0
      simpa using h
    exact ((congrArg (fun w => Ĩ (T w)) (HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero
      (kpFinitePlace_natCast_ne_zero v) hμ hI hr x hx)).trans (congrArg Ĩ (map_zero T))).trans hzero
  let _ := (D₀).adelicTopology
  have hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm)) ω
      (kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω) :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω _).mpr rfl
  let Z : Set (Subgroup.center (leviPreimage (BlockShape.singletons r) σv)) :=
    letI := Dv.topology
    letI : LocallyCompactSpace (GeneralLinear r Fv) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace Fv r
    letI : LocallyCompactSpace (σv).Extension := Dv.locallyCompactSpace
    {z | ∃ hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c,
      ((kpParabolicTriple σv Dv (kpFinitePlace_natCast_ne_zero v)
          (BlockShape.singletons r)).inverseHalfModulus
          (z : leviPreimage (BlockShape.singletons r) σv) : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
          ⟨jv z.1.1, kpPowerCenterPreimage_le_borelPreimage D₀ c hz⟩ : ℂ) = 1}
  have hU : letI := Dv.topology
      ∀ f ∈ S, ∀ u ∈ (kpParabolicTriple σv Dv (kpFinitePlace_natCast_ne_zero v)
          (BlockShape.singletons r)).U, ∀ e : (D₀).cocycle.Extension,
        Ĩ f (jv u * e) = Ĩ f e :=
    fun f hf u hu e => apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D₀ hA₀
      (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA₀ hσ).lift
      (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA₀ hσ).isUnipotentLift
      (hLaw f hf).2
      (.inl v) (kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu) e
  have hZ : ∀ (w w' : Equiv.Perm (Fin r)) (g g' : (σv).Extension)
      (hg : projection σv g = permutation r Fv w) (hg' : projection σv g' = permutation r Fv w'),
      w ≠ w' → ∃ z ∈ Z,
        kpWeylTwist σv hg P.centralCharacter z ≠ kpWeylTwist σv hg' P.centralCharacter z := by
    intro w w' g g' hg hg' hww
    have hr : r ≠ 0 := fun h => hww (Equiv.ext fun i => absurd i.isLt (by omega))
    refine Exists.elim (exists_kpWeylTwist_ne_of_isKPAdelicExceptionalCharacter hζ c hc ρ hJ s hs v
      ω hexc hl P.centralCharacter hP hww hg hg') fun z hz => ?_
    refine Exists.elim hz fun t ht => ⟨z, Exists.intro ht.2.1 ?_, ht.2.2⟩
    refine (congrArg₂ (· * ·)
      (kpParabolicTriple_inverseHalfModulus_of_diagonal hr Dv (kpFinitePlace_natCast_ne_zero v)
        z.1 t ht.1)
      (borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal hζ c hc ρ hJ s hs v z.1.1 t ht.1
        _)).trans (inv_mul_cancel₀ ?_)
    exact Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))) _).ne'
  have hZΦ : letI := Dv.topology
      letI : LocallyCompactSpace (GeneralLinear r Fv) :=
        LocalFieldTopology.generalLinear_locallyCompactSpace Fv r
      letI : LocallyCompactSpace (σv).Extension := Dv.locallyCompactSpace
      ∀ f ∈ S, ∀ z ∈ Z, ∀ e : (D₀).cocycle.Extension,
        ((kpParabolicTriple σv Dv (kpFinitePlace_natCast_ne_zero v)
            (BlockShape.singletons r)).inverseHalfModulus
            (z : leviPreimage (BlockShape.singletons r) σv) : ℂ) *
          Ĩ f (jv ((z : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) * e) =
        (kpWeylTwist σv hg P.centralCharacter z : ℂ) * Ĩ f e :=
    fun f hf z hzZ e => Exists.elim hzZ fun hz hmod => mul_mul_mul_eq_of_mul_eq_one hmod
      (congrArg Units.val (kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding hζ c hc ρ
        hJ s hs v σ hσ ω _ hω₁ P.centralCharacter hP hg z hz))
      ((hLaw f hf).1 ⟨_, hz⟩ e)
  exact apply_eq_zero_of_mem_ker_of_rightTranslationIntertwiners σv Dv
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlaceCoefficientCharacter hζ v ε hε) jv S Ĩ
    hlin (fun f hf k => hequiv f hf (jv k)
      (rightTranslation_mem_kpArchimedeanFiniteEisensteinSections D₀ c hOpen hπ hA₀ σ hσ ω hf
        (h := jv k) (infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ v ((Φv).symm k))))
    (exists_eq_mul_kpFinitePlaceAdelicEmbedding hζ c hc ρ hJ s hs v) P hU Z hZ hg hZΦ I
    (HasKPIntertwiningIntegral.ne_zero_of_rank_ne_zero (kpFinitePlace_natCast_ne_zero v) hμ hI hr)
    hT hx

end FinitePlace

/-- Global kernel comparison and continuation on compact-finite sections suffice for local
factorization of the exceptional residue on these sections. -/
def KPExceptionalResidueLocalFactorizationKFiniteReduction : Prop :=
  KPExceptionalGlobalKernelKFiniteStatement.{u} → KPEisensteinContinuationKFiniteStatement.{u} →
    KPExceptionalResidueLocalFactorizationKFiniteStatement.{u}

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem kpExceptionalResidueLocalFactorizationKFinite_of_inputs :
    KPExceptionalResidueLocalFactorizationKFiniteReduction.{u} := by
  intro hK hC K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε ω l hω hl hexc χ hχ Λ
    hΛ Eis U hE hm θ hθ
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hμA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  obtain ⟨Ĩ, hlin, hprop⟩ := exists_longMap_kFinite
    (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    ω hμA
    (hK K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
    (hC K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
    hω hl hexc hχ hΛ hE hm hθ
  intro v Dv hDv P hP g hg
  refine fun μ hμ I hI f hf => ?_
  refine kpArchimedeanFiniteEisensteinSections_le_iSup_range hζ c hc ρ hJ s hs hcoeff v hTor
    hOpen hπ hε hω Dv hDv P hP ?_ f hf
  intro T hT
  have hTx := hT.1
  refine ⟨hT, fun z hz => ?_⟩
  with_reducible
    exact (hprop (T z) (hTx z)).2.2.mpr (longMap_eq_zero_kFinite hζ c hc ρ hJ s hs hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ω hε hl hexc hlin (fun f hf => (hprop f hf).1) (fun f hf => (hprop f hf).2.1)
      v Dv P hP hg (μ := μ) hμ (I := I) hI (T := T) hT (x := z) hz)

end Langlands.KazhdanPatterson
