import Langlands.Representation.RealReductive.AbelianCartanWeylIntegration
import Langlands.Representation.RealReductive.CartanExponentialDiscriminant
import Langlands.Representation.RealReductive.CartanWeylPairingLocalization
import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.CompactCartanMomentIntegration
import Langlands.Representation.RealReductive.ConnectedCartanCommutativity
import Langlands.Representation.RealReductive.DiscreteSeriesCharacterOrthogonality

/-! # Localization of a global character pairing to a compact Cartan moment -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.LinearLieGroup Langlands.QuotientIntegration Set
open Langlands.Archimedean
open scoped Langlands.RealReductive InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private conj_eq_of_orbit_eq from Langlands.Representation.RealReductive.CartanWeylFibres
open private conjSubalgebra_mul from
  Langlands.Representation.RealReductive.CartanFrameCompact

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔟 𝔥 : LieSubalgebra ℝ R.lieAlgebra}


/-- On each noncompact θ-stable Cartan, some compatible measures give zero orbital
integral at almost every regular point. -/
def HasVanishingNoncompactOrbitalIntegrals (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (f : R.zeroGroup → ℂ) : Prop :=
  ∀ 𝔟 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔟 → ¬ R.IsCompactCartan 𝔟 →
    ∃ (η : Measure (R.cartanSubgroup 𝔟)) (_ : η.IsHaarMeasure) (_ : IsMulRightInvariant η)
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔟))),
      IsCompatible (R.cartanSubgroup 𝔟) μ η ν ∧
      ∀ᵐ t : R.cartanSubgroup 𝔟 ∂η, R.IsRegular (t : G) →
        cartanOrbitalIntegral 𝔟 ν (t : R.zeroGroup) f = 0

variable [ConnectedSpace G]

private theorem exists_finset_regularConjugates_of_connected
    (h𝔥 : R.IsThetaStableCartan 𝔥) :
    ∃ S : Finset (Set R.zeroGroup), R.cartanRegularConjugates 𝔥 ∈ S ∧
      (∀ s ∈ S, ∃ 𝔟, R.IsThetaStableCartan 𝔟 ∧ R.cartanRegularConjugates 𝔟 = s) ∧
      (⋃ s : ↥S, (s : Set R.zeroGroup)) = {g : R.zeroGroup | R.IsRegular (g : G)} := by
  classical
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨A, hA, hRep⟩ := R.exists_finset_cartanSubalgebra_conj hI
  choose a ha using fun i : ↥A => R.exists_thetaStableCartan_conj hI (hA i i.property)
  let b (i : ↥A) := R.conjSubalgebra (a i : G) i
  let S := insert (R.cartanRegularConjugates 𝔥)
    (Finset.univ.image (fun i : ↥A => R.cartanRegularConjugates (b i)))
  have hmem : R.cartanRegularConjugates 𝔥 ∈ S := Finset.mem_insert_self _ _
  have hb (s : ↥S) : ∃ 𝔠, R.IsThetaStableCartan 𝔠 ∧ R.cartanRegularConjugates 𝔠 = s.val := by
    rcases Finset.mem_insert.mp s.property with hs | hs
    · exact ⟨𝔥, h𝔥, hs.symm⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
      exact ⟨b i, ha i, hi⟩
  refine ⟨S, hmem, fun s hs => hb ⟨s, hs⟩, ?_⟩
  ext g
  rw [mem_iUnion]
  constructor
  · rintro ⟨s, hg⟩
    obtain ⟨𝔠, _, hEq⟩ := hb s
    rw [← hEq] at hg
    obtain ⟨x, h, hh, rfl⟩ := hg
    simpa only [mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      (R.isRegular_conjugate_iff (x : G)⁻¹ (h : G)).mpr hh
  · intro hg
    let 𝔠 := R.fixedSubalgebra (g : G)
    obtain ⟨i, hi, k, hk⟩ :=
      hRep 𝔠 (R.isCartanSubalgebra_fixedSubalgebra_of_innerType hI hg)
    let j : ↥A := ⟨i, hi⟩
    have he : R.conjSubalgebra ((a j * k : R.zeroGroup) : G) 𝔠 = b j := by
      change R.conjSubalgebra ((a j : G) * (k : G)) 𝔠 = b j
      rw [conjSubalgebra_mul, hk]
    have hmap : (R.cartanSubgroup 𝔠).map (MulAut.conj (a j * k)).toMonoidHom =
        R.cartanSubgroup (b j) := by
      rw [← R.cartanSubgroup_conjSubalgebra, he]
    have hEq := R.cartanRegularConjugates_eq_of_map_cartanSubgroup _ hmap
    refine ⟨⟨R.cartanRegularConjugates (b j), Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩, ?_⟩
    change g ∈ R.cartanRegularConjugates (b j)
    rw [← hEq]
    exact ⟨1, ⟨g, R.mem_cartanSubgroup_fixedSubalgebra g⟩, hg, by simp⟩

section Haar
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The regular locus has full Haar measure on a connected full slice. -/
theorem ae_isRegular_of_connected_fullSlice (h : R.zeroGroup = ⊤)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∀ᵐ g : R.zeroGroup ∂μ, R.IsRegular (g : G) := by
  let e := R.fullSliceEquiv h
  have : ConnectedSpace R.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  let Z := R.zeroGroupToUnits.range
  have hZ : IsClosed (Z : Set 𝔸ˣ) := by
    rw [show (Z : Set 𝔸ˣ) = Set.range R.zeroGroupToUnits from MonoidHom.coe_range _]
    exact R.isClosedEmbedding_zeroGroupToUnits.isClosed_range
  let e : R.zeroGroup ≃ₜ* Z := rangeHomeomorph R.isClosedEmbedding_zeroGroupToUnits
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
  let p := R.weylDiscriminantNumerator
  have hp : AnalyticOnNhd ℝ p.val univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id p.property
  have he (z : R.zeroGroup) : ((e z : Z) : 𝔸ˣ) = R.toUnits (z : G) := rfl
  have hne (z : Z) : ∃ x ∈ connectedComponent z, p.val (x : 𝔸ˣ) ≠ 0 := by
    obtain ⟨Y, _, hY, _⟩ := R.exists_regular_exp_fixedSubalgebra_eq_cartan h𝔥
    let x : R.zeroGroup := ⟨R.exp Y, h.symm ▸ Subgroup.mem_top _⟩
    have hx : x ∈ connectedComponent (e.symm z) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    have hr : R.IsRegular (x : G) := hY
    refine ⟨e x, ?_, ?_⟩
    · have h := e.continuous.image_connectedComponent_subset (e.symm z) (mem_image_of_mem e hx)
      change e x ∈ connectedComponent (e (e.symm z)) at h
      rwa [e.apply_symm_apply] at h
    · rw [he]
      exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (x : G)).mp hr
  have hae := (isExpLieAlgebra_of_isClosed Z hZ).ae_ne_zero_of_analytic (μ.map e) hp hne
  have hme : Measurable e := e.continuous.measurable
  filter_upwards [ae_of_ae_map hme.aemeasurable hae] with z hz
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (z : G)).mpr hz

end Haar

/-- If all noncompact terms vanish, only the compact Cartan contributes to the pairing. -/
theorem integral_mul_regularCharacter_of_noncompact_vanishing (h : R.zeroGroup = ⊤)
    (h𝔥 : R.IsCompactCartan 𝔥)
    {π : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ f : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    (hInt : Integrable (fun g => f g * Θ g) μ)
    (hV : R.HasVanishingNoncompactOrbitalIntegrals μ f) :
    (∫ g, f g * Θ g ∂μ) = ∫ g in R.cartanRegularConjugates 𝔥, f g * Θ g ∂μ := by
  classical
  obtain ⟨S, hMem, hRep, hCover⟩ := exists_finset_regularConjugates_of_connected h𝔥.isThetaStableCartan
  let t : ↥S := ⟨R.cartanRegularConjugates 𝔥, hMem⟩
  choose b hb hSet using fun i : ↥S => hRep i i.property
  have hMeas (i : ↥S) : MeasurableSet i.val :=
    hSet i ▸ R.measurableSet_cartanRegularConjugates (b i)
  have hDis : Pairwise fun i j : ↥S => Disjoint i.val j.val := by
    intro i j hij
    rw [← hSet i, ← hSet j]
    rw [Set.disjoint_left]
    rintro g ⟨x, p, hp, hg⟩ ⟨y, q, _, hg'⟩
    let a := y * x⁻¹
    have ha := R.map_cartanSubgroup_of_regular_conjugate (hb i).1 (hb j).1 hp p.property q.property
      a (conj_eq_of_orbit_eq (hg.trans hg'.symm))
    apply hij
    apply Subtype.ext
    rw [← hSet i, ← hSet j]
    exact R.cartanRegularConjugates_eq_of_map_cartanSubgroup a ha
  have hZero (i : ↥S) (hi : i ≠ t) : ∫ g in i.val, f g * Θ g ∂μ = 0 := by
    rw [← hSet i]
    by_cases hr : R.IsCompactCartan (b i)
    · obtain ⟨k, hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan hr h𝔥
      let a : R.zeroGroup := ⟨k, h.symm ▸ Subgroup.mem_top _⟩
      have ha : R.conjSubalgebra (a : G) (b i) = 𝔥 := hk
      have hMap : (R.cartanSubgroup (b i)).map (MulAut.conj a).toMonoidHom = R.cartanSubgroup 𝔥 := by
        rw [← R.cartanSubgroup_conjSubalgebra, ha]
      exfalso
      apply hi
      apply Subtype.ext
      rw [← hSet i]
      exact R.cartanRegularConjugates_eq_of_map_cartanSubgroup a hMap
    · obtain ⟨μH, hH, hRight, ν, hComp, hv⟩ := hV (b i) (hb i) hr
      rw [R.setIntegral_mul_regularCharacter_of_abelianCartan
        (R.commute_of_mem_cartanSubgroup_of_connected (hb i).1) R.isInnerType_of_connectedSpace
        (hb i) hχ hΘ hComp hInt]
      suffices h : (∫ h : R.cartanSubgroup (b i),
          ((|R.weylDiscriminant (h : G)| : ℝ) : ℂ) * cartanOrbitalIntegral (b i) ν (h : R.zeroGroup) f *
            Θ h ∂μH) = 0 by rw [h, mul_zero]
      rw [← integral_zero (R.cartanSubgroup (b i)) ℂ]
      apply integral_congr_ae
      filter_upwards [hv] with h hvh
      by_cases hh : R.IsRegular (h : G)
      · rw [hvh hh, mul_zero, zero_mul]
      · have hD : R.weylDiscriminant (h : G) = 0 := not_not.mp hh
        simp [hD]
  calc
    (∫ g, f g * Θ g ∂μ) = ∫ g in ⋃ i : ↥S, i.val, f g * Θ g ∂μ := by
      rw [hCover]
      exact integral_eq_setIntegral (R.ae_isRegular_of_connected_fullSlice h h𝔥.1 μ) _
    _ = ∑ i : ↥S, ∫ g in i.val, f g * Θ g ∂μ :=
      integral_iUnion_fintype hMeas hDis (fun _ => hInt.integrableOn)
    _ = ∫ g in t.val, f g * Θ g ∂μ :=
      Finset.sum_eq_single t (fun i _ hi => hZero i hi) (fun h => (h (Finset.mem_univ _)).elim)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    [MeasurableSpace (R.compactCartanSubgroup 𝔥)] [BorelSpace (R.compactCartanSubgroup 𝔥)]
    {τ : Measure (R.compactCartanSubgroup 𝔥)} [IsProbabilityMeasure τ]

/-- With vanishing on noncompact Cartans, the whole-group integral is the compact
Cartan moment divided by the Weyl order. -/
theorem integral_mul_regularCharacter_eq_inv_mul_cartanMoment
    (h : R.zeroGroup = ⊤) (h𝔱 : R.IsCompactCartan 𝔥)
    [τ.IsHaarMeasure] {π : HilbertRepresentation.{v,w} G} {χ : R.splitComponent →* ℂˣ}
    {Θ : R.zeroGroup → ℂ} (hχ : Continuous χ) (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    {f : G → ℂ} (hf : Continuous f) (hInt : Integrable (fun g : R.zeroGroup => f g * Θ g) μ)
    (hV : R.HasVanishingNoncompactOrbitalIntegrals μ (fun g => f g)) :
    (∫ g, f (g : G) * Θ g ∂μ) =
      (Nat.card (R.cartanWeylGroup 𝔥) : ℂ)⁻¹ * R.cartanMoment h 𝔥 μ τ f Θ := by
  obtain rfl := BorelSpace.measurable_eq (α := R.zeroGroup)
  let H := R.cartanSubgroup 𝔥
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have : LocallyCompactSpace H := hHc.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : SecondCountableTopology (LeftQuotient H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hHc
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar
    R.isInnerType_of_connectedSpace μ
  let η := τ.map (R.compactCartanInclusionEquiv h𝔱)
  have : η.IsHaarMeasure := (R.compactCartanInclusionEquiv h𝔱).isHaarMeasure_map τ
  have : IsMulRightInvariant η := ⟨fun g => by
    have he : (fun x : H => x * g) = fun x => g * x := funext fun x =>
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp
        (R.cartanSubgroup_le_centralizer_of_compactCartan h𝔱 g x.2))
    rw [he, map_mul_left_eq_self]⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hHc μ η
  rw [integral_mul_regularCharacter_of_noncompact_vanishing h h𝔱 hχ hΘ hInt hV,
    R.setIntegral_mul_regularCharacter_of_abelianCartan
      (R.commute_of_mem_cartanSubgroup_of_connected h𝔱.1) R.isInnerType_of_connectedSpace h𝔱.isThetaStableCartan
    hχ hΘ hν hInt, R.cartanMoment_eq_quotient h h𝔱 hν hf Θ]


/-- Nonvanishing of the compact Cartan moment detects equivalence if the coefficient
has vanishing orbital integrals on noncompact Cartans and its character pairing is
absolutely convergent. -/
theorem isEquivalent_of_cartanMoment_ne_zero
    (h : R.zeroGroup = ⊤) (h𝔱 : R.IsCompactCartan 𝔥) [τ.IsHaarMeasure]
    {π : HilbertRepresentation.{v,w} G} {σ : HilbertRepresentation.{v,w'} G}
    (hiπ : π.IsIrreducible) (hdπ : IsDiscreteSeries R π μ)
    (hiσ : σ.IsIrreducible) (hdσ : IsDiscreteSeries R σ μ)
    {x : π.Space} (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction (R := R) σ 1 μ Θ)
    (hInt : Integrable (fun g : R.zeroGroup => ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * Θ g) μ)
    (hV : R.HasVanishingNoncompactOrbitalIntegrals μ
      (fun g => ⟪x, π.action (g : G)⁻¹ x⟫_ℂ))
    (hn : R.cartanMoment h 𝔥 μ τ (fun g => ⟪x, π.action g⁻¹ x⟫_ℂ) Θ ≠ 0) :
    π.IsEquivalent σ := by
  have hI := R.isInnerType_of_connectedSpace
  apply isEquivalent_of_discreteSeries_character_integral_ne_zero hI h hiπ hdπ hiσ hdσ hx hΘ
  have hf : Continuous (fun g : G => ⟪x, π.action g⁻¹ x⟫_ℂ) :=
    (continuous_inner_action_right (π := π) x x).comp continuous_inv
  have hχ : Continuous (1 : R.splitComponent →* ℂˣ) := continuous_const
  have : Finite (R.cartanWeylGroup 𝔥) :=
    R.finite_cartanWeylGroup_of_thetaStable hI h𝔱.isThetaStableCartan
  rw [R.integral_mul_regularCharacter_eq_inv_mul_cartanMoment (τ := τ) h h𝔱 hχ hΘ hf hInt hV]
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos))) hn

end Langlands.RealReductive.RealReductiveGroup
