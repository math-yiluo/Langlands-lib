import Langlands.Representation.RealReductive.DiscreteSeriesCartanMomentRecognition
import Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing
import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroReductionProof

/-! # Recognition of discrete series by integration against an inverse coefficient -/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis
open scoped ContDiff Manifold InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {π : HilbertRepresentation.{v,w} G} {σ : HilbertRepresentation.{v,w'} G}
  {x : π.Space} {y : σ.Space}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On the full slice, a nonzero coefficient pairing intertwines two discrete series.
The two square-integrability hypotheses suffice for all the integrals of the pairing. -/
theorem isEquivalent_of_discreteSeries_coefficient_pairing_ne_zero
    (hI : R.IsInnerType) (h : R.zeroGroup = ⊤)
    (hiπ : π.IsIrreducible) (hdπ : IsDiscreteSeries R π μ)
    (hiσ : σ.IsIrreducible) (hdσ : IsDiscreteSeries R σ μ)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    (hy : y ∈ kFiniteVectors (linearRepresentation σ.action) R.maximalCompact)
    (hn : (∫ g : R.zeroGroup, ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * ⟪y, σ.action (g : G) y⟫_ℂ ∂μ) ≠ 0) :
    π.IsEquivalent σ := by
  let S := R.zeroReductive hI
  let p := π.restrict R.zeroGroup
  let s := σ.restrict R.zeroGroup
  let j := R.fullSliceEquiv h
  have hp : p.IsIrreducible :=
    ⟨hiπ.1, fun W hc hi => hiπ.2 W hc fun g z hz => hi (j.symm g) z hz⟩
  have hs : s.IsIrreducible :=
    ⟨hiσ.1, fun W hc hi => hiσ.2 W hc fun g z hz => hi (j.symm g) z hz⟩
  have hup := R.isUnitary_restrict_zeroGroup π hdπ.1
  have hus := R.isUnitary_restrict_zeroGroup σ hdσ.1
  have hap := S.isAdmissible_of_isIrreducible_isUnitary p hp hup
  have has := S.isAdmissible_of_isIrreducible_isUnitary s hs hus
  have hx' : x ∈ harishChandraSpace S p.toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors S p.toFrechet hap]
    exact (R.mem_kFiniteVectors_restrict_iff hI π x).2 hx
  have hy' : y ∈ harishChandraSpace S s.toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors S s.toFrechet has]
    exact (R.mem_kFiniteVectors_restrict_iff hI σ y).2 hy
  have := R.isInvInvariant_zeroGroup_haar hI μ
  have hint (a : harishChandraSpace S p.toFrechet) (b : harishChandraSpace S s.toFrechet) :
      Integrable (pairingIntegrand p s x (hcSubtype S p a) (hcSubtype S s b) y) μ := by
    have ha := hdπ.2 x hx _ ((R.mem_kFiniteVectors_restrict_iff hI π _).1 a.2.1)
    -- Move the action to the second argument before applying Hölder.
    have hb' := hdσ.2 _ ((R.mem_kFiniteVectors_restrict_iff hI σ _).1 b.2.1) y hy
    apply (ha.integrable_mul (hb'.comp_measurePreserving (Measure.measurePreserving_inv μ))).congr
    filter_upwards with g
    exact congrArg (fun z => ⟪x, π.action (g : G) a.val⟫_ℂ * z)
      (inner_action_inv_right hdσ.1 g b.val y)
  have := R.isMulRightInvariant_zeroGroup_haar hI μ
  have : SFinite μ := by
    let := R.locallyCompactSpace_zeroGroup
    let := R.secondCountableTopology_zeroGroup
    infer_instance
  have hB : pairingForm (hcSubtype S p) (hcSubtype S s) x y μ hint ≠ 0 := by
    intro hzero
    have hz : (∫ g, pairingIntegrand p s x x y y g ∂μ) = 0 :=
      congrArg (fun B => B ⟨x, hx'⟩ ⟨y, hy'⟩) hzero
    apply hn
    have he := integral_normalizedInverseCoefficient_mul_inner hI μ π hdσ.1 x 1 y
    rw [show (∫ g, pairingIntegrand (π.restrict R.zeroGroup) (σ.restrict R.zeroGroup)
        x x y y g ∂μ) = 0 from hz, mul_zero] at he
    simpa [RealReductiveGroup.normalizedInverseCoefficient] using he
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_pairingForm_ne_zero
    (isHarishChandraModuleOf_harishChandra S p.toFrechet)
    (isHarishChandraModuleOf_harishChandra S s.toFrechet) hup hus hap has hp hs hint hB
  exact ⟨U.toContinuousLinearEquiv, fun g z => hU (j.symm g) z⟩

private theorem integral_trace_difference {H : Type*} [MeasurableSpace H] {μ : Measure H} {n : ℕ}
    {f Θ : H → ℂ} (c : Fin n → H → ℂ) (h : Integrable (fun g => f g * Θ g) μ)
    (hc : ∀ i, Integrable (fun g => f g * c i g) μ) :
    Integrable (fun g => f g * (Θ g - ∑ i, c i g)) μ ∧
      (∫ g, f g * (Θ g - ∑ i, c i g) ∂μ) =
        (∫ g, f g * Θ g ∂μ) - ∑ i, ∫ g, f g * c i g ∂μ := by
  have hs := integrable_finsetSum Finset.univ (fun i _ => hc i)
  simp only [mul_sub, Finset.mul_sum]
  exact ⟨h.sub hs, by rw [integral_sub h hs, integral_finsetSum _ (fun i _ => hc i)]⟩

/-- If a square-integrable continuous bi-`K`-finite function pairs nontrivially with
a discrete-series character, it pairs nontrivially with a `K`-finite diagonal coefficient.
The order-zero cutoff argument works here with the two `L²` bounds. -/
theorem exists_diagonal_of_discreteSeries_character_integral_ne_zero
    (hR : R.IsInnerType) (hirr : π.IsIrreducible) (ht : IsDiscreteSeries R π μ)
    {χ : R.splitComponent →* ℂˣ} {Θ : R.zeroGroup → ℂ}
    (hχ : ∀ (a : R.splitComponent) (x : π.Space),
      π.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x)
    (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    {f : R.zeroGroup → ℂ} (hf : Continuous f) (h₂ : MemLp f 2 μ)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : R.maximalCompact × R.maximalCompact => fun g : R.zeroGroup =>
        f (Subgroup.inclusion R.maximalCompact_le_zeroGroup k.1 * g *
          Subgroup.inclusion R.maximalCompact_le_zeroGroup k.2))))
    (hn : (∫ g, f g * Θ g ∂μ) ≠ 0) :
    ∃ z ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact,
      (∫ g, f g * ⟪z, π.action (g : G) z⟫_ℂ ∂μ) ≠ 0 := by
  have hi : Integrable (fun g => f g * Θ g) μ := by
    by_contra h
    exact hn (integral_undef h)
  let := hirr.1
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := (R.zeroReductive hR).expChartedSpace
  let := (R.zeroReductive hR).lieGroup ∞
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hχc := continuous_splitCharacter_of_action (R := R) π χ (by simpa using hχ)
  have ha := R.isAdmissible_of_isIrreducible_of_scalar hR π hirr ht.1
    (fun a => (↑((χ a)⁻¹) : ℂ)) hχ
  -- A smooth test on the zero group can be used in the distributional identity.
  have htest (F : R.zeroGroup → ℂ)
      (hs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞ F)
      (hc : HasCompactSupport F) : R.extendTestFunction hR χ F ∈ TestFunction R χ := by
    apply R.extendTestFunction_mem_testFunction hR χ hχc
    exact ((R.zeroReductive hR).mem_testFunction_of_fullSlice (R.zeroGroup_zeroReductive hR)
      (R.zeroReductive_lieSplitComponent hR)).mpr ⟨hs, hc⟩
  have hext (F : R.zeroGroup → ℂ) (x : R.zeroGroup) :
      R.extendTestFunction hR χ F (x : G) = F x := congrFun (R.extendTestFunction_restrict hR χ F) x
  have hloc : LocallyIntegrable Θ μ := by
    refine locallyIntegrable_of_integrable_bump_mul (E := (R.zeroReductive hR).lieAlgebra)
      fun φ hφ hc => ?_
    have hs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hφ
    simpa only [hext] using hΘ.2.1 _ (htest _ hs (hc.comp_left Complex.ofReal_zero))
  let j := Subgroup.inclusion R.maximalCompact_le_zeroGroup
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨E, η, hE, hc, hcont, he, hfE⟩ := OrderZero.translate_space j hj hf hfin
  obtain ⟨n, v, ho, hstable, hK, hcomp⟩ := OrderZero.common_trace
    R.maximalCompact_le_zeroGroup μ π η hc ha
  let c (i : Fin n) (g : R.zeroGroup) := ⟪v i, π.action (g : G) (v i)⟫_ℂ
  have hcc (i : Fin n) : Continuous (c i) := continuous_coefficient R π (v i) (v i)
  have hdiag (i : Fin n) : Integrable (fun g => f g * c i g) μ :=
    h₂.integrable_mul (ht.2 _ (hK i) _ (hK i))
  suffices heq : (∫ g, f g * Θ g ∂μ) = ∑ i, ∫ g, f g * c i g ∂μ by
    rw [heq] at hn
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨v i, hK i, hi⟩
  let D (g : R.zeroGroup) := Θ g - ∑ i, c i g
  have hd : LocallyIntegrable D μ := hloc.sub
    (continuous_finsetSum _ (fun i _ => hcc i)).locallyIntegrable
  obtain ⟨hiD, hdiff⟩ := integral_trace_difference c hi hdiag
  apply sub_eq_zero.mp
  rw [← hdiff]
  apply OrderZero.pairing_zero j hj η hcont he _ hfE hiD
  apply OrderZero.continuous_pairing_zero (V := (R.zeroReductive hR).lieAlgebra) μ j η hd
  intro F hF heF x
  have htestF := htest _ (hF x).1 (hF x).2
  obtain ⟨T, -, htr, hI⟩ := hΘ.2.2 _ htestF
  have hiF := hΘ.2.1 _ htestF
  simp only [hext] at hiF htr
  have hcoeff (i : Fin n) : Integrable (fun g => F x g * c i g) μ :=
    ((hF x).1.continuous.mul (hcc i)).integrable_of_hasCompactSupport (hF x).2.mul_right
  unfold D
  rw [(integral_trace_difference c hiF hcoeff).2, ← htr]
  exact sub_eq_zero.mpr (hcomp F (fun y => ⟨(hF y).1.continuous, (hF y).2⟩) heF x T
    (fun y => by simpa only [hext] using (hI y).2))

set_option maxHeartbeats 600000 in
/-- Nonvanishing of the global character integral for an inverse diagonal coefficient
of a discrete series detects equivalence on a group equal to its norm-one subgroup. -/
theorem isEquivalent_of_discreteSeries_character_integral_ne_zero
    (hI : R.IsInnerType) (h : R.zeroGroup = ⊤)
    (hiπ : π.IsIrreducible) (hdπ : IsDiscreteSeries R π μ)
    (hiσ : σ.IsIrreducible) (hdσ : IsDiscreteSeries R σ μ)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction (R := R) σ 1 μ Θ)
    (hn : (∫ g : R.zeroGroup, ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * Θ g ∂μ) ≠ 0) :
    π.IsEquivalent σ := by
  have := R.isInvInvariant_zeroGroup_haar hI μ
  let f (g : R.zeroGroup) := ⟪x, π.action (g : G)⁻¹ x⟫_ℂ
  have hf : Continuous f := (continuous_inner_action_right (π := π) x x).comp
    continuous_subtype_val.inv
  have h₂ := (hdπ.2 x hx x hx).comp_measurePreserving (Measure.measurePreserving_inv μ)
  change MemLp f 2 μ at h₂
  have he : R.normalizedInverseCoefficient π x 1 = f := by
    ext g
    simp [normalizedInverseCoefficient, f]
  have hfin := finiteDimensional_span_translates_normalizedInverseCoefficient hdπ.1 hx 1
  rw [he] at hfin
  have hχ (a : R.splitComponent) (z : σ.Space) :
      σ.action (a : G) z = (↑(((1 : R.splitComponent →* ℂˣ) a)⁻¹) : ℂ) • z := by
    have ha : (a : G) = 1 := R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hI
      (h.symm ▸ Subgroup.mem_top _) a.property
    simp [ha]
  obtain ⟨y, hy, hxy⟩ := exists_diagonal_of_discreteSeries_character_integral_ne_zero
    hI hiσ hdσ hχ hΘ hf h₂ hfin hn
  exact isEquivalent_of_discreteSeries_coefficient_pairing_ne_zero hI h hiπ hdπ hiσ hdσ hx hy hxy

namespace RealReductiveGroup

/-- At the given Cartan and Haar measure, every irreducible discrete series has a
`K`-finite inverse diagonal coefficient with nonzero global pairing against the
character of a discrete series with a regular parameter. -/
def HasDiscreteSeriesPairingDetection (S : RealReductiveGroup 𝔸 G)
    (𝔱 : LieSubalgebra ℝ S.lieAlgebra) [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
    (ν : Measure S.zeroGroup) : Prop :=
  ∀ π : HilbertRepresentation.{v,w} G, π.IsIrreducible → IsDiscreteSeries S π ν →
    ∃ x ∈ kFiniteVectors (linearRepresentation π.action) S.maximalCompact,
    ∃ (σ : HilbertRepresentation.{v,w'} G) (lam : 𝔱 →ₗ[ℝ] ℂ) (Θ : S.zeroGroup → ℂ),
      σ.IsIrreducible ∧ IsDiscreteSeries S σ ν ∧ S.IsHarishChandraParameter 𝔱 lam ∧
      S.IsRegularParameter 𝔱 lam ∧ IsRegularCharacterFunction (R := S) σ 1 ν Θ ∧
      S.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ ∧
      (∫ g : S.zeroGroup, ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * Θ g ∂ν) ≠ 0

/-- Nonzero global pairings suffice for exhaustion, even when the detecting
representations are in another Hilbert universe. -/
theorem HasDiscreteSeriesPairingDetection.exhaustion [ConnectedSpace G]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
    (hdetect : R.HasDiscreteSeriesPairingDetection.{u,v,w,w'} 𝔱 μ) :
    R.HasDiscreteSeriesParameterExhaustion.{u,v,w} 𝔱 μ := by
  intro π hi hπ
  obtain ⟨x, hx, σ, lam, Θ, his, hs, hlam, hr, hΘ, hformula, hn⟩ := hdetect π hi hπ
  obtain ⟨e, he⟩ := isEquivalent_of_discreteSeries_character_integral_ne_zero
    R.isInnerType_of_connectedSpace
    (R.zeroGroup_eq_top_of_isCompactCartan h𝔱) hi hπ his hs hx hΘ hn
  refine ⟨lam, h𝔱, hlam, hr, inferInstance, hi, hπ, 1, Θ, ⟨hΘ.1, hΘ.2.1, ?_⟩, hformula⟩
  intro φ hφ
  apply hasTraceOn_of_continuousLinearEquiv σ.action π.action R.zeroGroup μ φ _ e.symm _
    (hΘ.2.2 φ hφ)
  intro g y
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

end RealReductiveGroup
end Langlands.RealReductive
