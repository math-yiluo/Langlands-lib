import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationProof
import Langlands.Covering.KazhdanPatterson.KPAdelicTailIntegralProduct
import Langlands.Covering.KazhdanPatterson.KPPlaceSetLongSphericalFactorization

/-! # A spherical star tensor with a nonzero long integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set _root_.MeasureTheory NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "G" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "a₀" => σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm)
local notation "places(" S ")" => Finset.disjSum S (Finset.univ : Finset (NumberField.InfinitePlace K))

/-- A spherical section induced from `χ` whose restricted Jacquet integral for the trivial
additive character is nonzero at the identity. -/
def IsKPSphericalStarTestTensor
    (H : ∀ v, Subgroup (D.localCocycle v).Extension)
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage p)
    (χ : kpAdelicLocalProduct D H →* ℂˣ) (S : Finset (Global.FinitePlace K)) (f : G → ℂ) : Prop :=
  letI := D.adelicTopology
  f ∈ borelInducedFunctions p U (kpAdelicLocalProduct D H) hB χ ∧
    IsKPSphericalPureTensorOutside D places(S) f ∧
    kpPlaceSetWhittakerIntegral U μ 1 (kpPlaceSetCover D places(S) : Set G) f 1 ≠ 0

set_option maxHeartbeats 850000 in
/-- For a continuous star character, the open-cell tensor has nonzero restricted Jacquet integral
at the identity for the trivial additive character. The exceptional set can include the
nonspherical places and the nonintegral components of a representative of the long Weyl lift. -/
theorem exists_kpSphericalStarTestTensor
    (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)
    {c : ℤ} {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D c σ ε ω)
    {H : ∀ v, Subgroup (D.localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D H)
    (hC : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    {χ : kpAdelicLocalProduct D H →* ℂˣ} (hχ : IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hC ω χ) :
    letI := D.adelicTopology
    ∃ (S : Finset (Global.FinitePlace K)) (b : D.RestrictedLocalCovers) (f : G → ℂ),
      (∀ v ∉ places(S), v ∈ kpNumberFieldTamePlaces n) ∧
      (∀ v ∉ places(S), D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v) ∧
      D.coverMap b = a₀ ∧ (∀ v ∉ places(S), b v ∈ D.liftedLevel v) ∧
      IsKPSphericalStarTestTensor D hOpen hπ hA σ hσ μ H
        (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ S f := by
  let := D.adelicTopology
  let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  have hχε (a : A) (h : kpAdelicLocalProduct D H) (hh : (h : G) = inl D.cocycle a) :
      χ h = ε a := by
    have hm := inl_mem_kpPowerCenterPreimage D c a
    rw [show h = ⟨inl D.cocycle a, hC hm⟩ from Subtype.ext hh, hχ.2.1 ⟨_, hm⟩, hω.2.1 a]
  let : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  obtain ⟨C, hCcompact, hCnhds⟩ := exists_compact_mem_nhds (0 : Adeles K)
  obtain ⟨Tbox, B, hBnhds, hbox⟩ := exists_finset_kpAdeleEval_box_subset hCnhds
  obtain ⟨Tχ, hTχ, hχlevel⟩ := exists_finset_kpLocalSphericalCharacter_eq_one D H hB χ hT hχ.1
  obtain ⟨b, hb⟩ := D.coverMap_surjective a₀
  have hqb := projection_eq_permGL_revPerm σ hσ hb.symm
  have hbadOpen := eventually_cofinite.mp hOpen
  have hbadTorus := eventually_cofinite.mp hH.2.2.2
  have hbadWeyl : {v | b v ∉ D.liftedLevel v}.Finite := b.eventually
  let T := Tbox ∪ Tχ ∪ hbadOpen.toFinset ∪ hbadTorus.toFinset ∪ hbadWeyl.toFinset
  let S := T.toLeft
  have hTS : T ⊆ places(S) := by
    intro v hv
    cases v with
    | inl v => simpa [S] using hv
    | inr v => simp
  have hS (v : V) (hv : v ∉ places(S)) :
      v ∉ Tχ ∧ IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
        D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v ∧ b v ∈ D.liftedLevel v := by
    have h : v ∉ T := fun hvT => hv (hTS hvT)
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      not_or, not_not] at h
    exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hSt v hv := hTχ v (hS v hv).1
  have hLo v hv := (hS v hv).2.1
  have hlam v hv := hχlevel v (hS v hv).1
  have hbL v hv := (hS v hv).2.2.2
  let e (v : V) : kpLocalTorusPreimage D v := 1
  have hw (v : V) (_ : v ∈ places(S)) (u : GeneralLinear r (F v))
      (hu : u ∈ upperUnipotent r (F v)) :
      (projection (D.localCocycle v) (b v))⁻¹ * u * projection (D.localCocycle v) (b v) ∈
        lowerUnipotent r (F v) := by
    rw [hqb v]
    exact permGL_revPerm_conj_mem_lowerUnipotent hu
  have hw' (v : V) (_ : v ∈ places(S)) (l : GeneralLinear r (F v))
      (hl : l ∈ lowerUnipotent r (F v)) :
      projection (D.localCocycle v) (b v) * l * (projection (D.localCocycle v) (b v))⁻¹ ∈
        upperUnipotent r (F v) := by
    rw [hqb v]
    exact permGL_revPerm_conj_mem_upperUnipotent hl
  let Ω (v : V) := B v ∩ (O v : Set (F v))
  have hΩ v (_ : v ∈ places(S)) : Ω v ∈ 𝓝 0 :=
    Filter.inter_mem (hBnhds v) ((isOpen_kpNumberFieldIntegralRings v).mem_nhds (O v).zero_mem)
  obtain ⟨φ, hφreal, hφ1, hφsupp, hlev, hslice, -⟩ :=
    exists_kpSeparationFactor_localData (hA := hA) (hH := hH) (hB := hB) (e := e) hπ hOpen hχ.1
      hSt hw hw' hΩ
  have hf := restrictedTensor_kpSeparationFactor_mem_borelInducedFunctions hOpen hπ σ hσ
    hSt hLo hlam hw hχε hχ.1 hlev hslice
  have hF := isGenuineLocalFactors_kpSeparationFactor (hA := hA) (hH := hH) (e := e) (φ := φ)
    hSt hlam hw hχε
  refine ⟨S, b, _, hSt, fun v hv => (hS v hv).2.2.1, hb, hbL, ⟨hf,
    isKPSphericalPureTensorOutside_restrictedTensor_kpSeparationFactor hSt hlam hw hχε, ?_⟩⟩
  rw [← map_one D.coverMap]
  have htriv : Continuous ((1 : AddChar (Adeles K) Circle) : Adeles K → Circle) := by
    simpa using (continuous_one : Continuous (1 : Adeles K → Circle))
  refine kpPlaceSetWhittakerIntegral_kpSeparationFactor_ne_zero hOpen hπ σ hσ μ hμ 1 htriv hF
    hSt hLo hlam hw hf.1 (fun v => rfl) (fun v _ => (D.liftedLevel v).one_mem)
    (fun v _ => rfl) hbL hb.symm hφreal hφ1 hφsupp hCcompact (δ := 0) le_rfl (by simp) ?_
  intro y hinside houtside
  refine ⟨hbox y (fun v hv => (hinside v (hTS (by simp [T, hv]))).1) (fun v _ => ?_), by simp⟩
  by_cases hv : v ∈ places(S)
  · exact (hinside v hv).2
  · exact houtside v hv

variable {m : ℕ}

set_option maxHeartbeats 400000 in
/-- For the trivial additive character at the identity, the restricted Jacquet integral is the
restricted long intertwining integral at the zero parameter. -/
theorem kpPlaceSetNormalizedLongIntertwining_zero_one_eq_trivialJacquet
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)
    (S : Finset (Global.FinitePlace K)) (hS : ∀ v ∉ places(S), v ∈ kpNumberFieldTamePlaces n)
    (f : D.cocycle.Extension → ℂ) :
    letI := D.adelicTopology
    kpPlaceSetNormalizedLongIntertwining D hOpen hπ hA σ hσ μ S f 0 1 =
      kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ 1
        (kpPlaceSetCover D places(S) : Set D.cocycle.Extension) f 1 := by
  let := D.adelicTopology
  let U₀ := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let W := permutationInversions (m + 1) (Fin.revPerm : Equiv.Perm (Fin (m + 1)))⁻¹
  have hdomain : {Y : W → Adeles K | borelUnipotentLift U₀ (weylInversionMatrix Fin.revPerm Y) ∈
        kpPlaceSetCover D places(S)} =
      AdelicCoordinateExhaustion.integralOutside W S := by
    ext Y
    change borelUnipotentLift U₀ (weylInversionMatrix Fin.revPerm Y) ∈ kpPlaceSetCover D places(S) ↔ _
    rw [borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ]
    change D.coverMap (kpWeylUnipotentFamily D hA Y) ∈ kpPlaceSetCover D places(S) ↔ _
    rw [coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff D hA hS,
      mem_integralOutside_iff_kpAdeleCoordinatesAt]
    constructor
    · intro h q hq i
      exact h (.inl q) (by simpa using hq) i
    · rintro h (q | w) hv i
      · exact h q (by simpa using hv) i
      · exact (hv (by simp)).elim
  simp only [kpPlaceSetNormalizedLongIntertwining, Pi.zero_apply, neg_zero,
    ← Pi.zero_def, flatBorelFamily_zero, kpPlaceSetIntertwiningIntegral,
    kpPlaceSetWhittakerIntegral, one_mul, mul_one, AddChar.one_apply, Circle.coe_one,
    borelIntertwiningIntegrand]
  rw [← hdomain]
  rfl

end Langlands.KazhdanPatterson
