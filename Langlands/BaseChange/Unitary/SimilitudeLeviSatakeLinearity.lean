import Langlands.BaseChange.Unitary.SimilitudeChartSatakeTwist
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ConstantTerm
import Batteries.Tactic.OpenPrivate

/-! # Linearity of spherical Satake integrals on the group and its Levis -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology TopologicalSpace Langlands.HarmonicAnalysis
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary.SimilitudeModel

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n) (P : StandardLeviShape C.unitary)

open private isClosed_T from Langlands.BaseChange.Unitary.SimilitudeSatake

private local instance : LocallyCompactSpace C.T := (isClosed_T C).locallyCompactSpace

private theorem integrable_of_torus_support (g : C.T → ℂ)
    (hg : ∀ t k : C.T, k ∈ C.torusLevel.subgroup → g (t * k) = g t)
    (X : Set C.G) (hX : IsCompact X)
    (hs : ∀ t, g t ≠ 0 → ∃ u : C.N, t.val * u.val ∈ X) :
    Integrable g C.torusHaar := by
  classical
  let U := C.torusLevel.subgroup
  let ĝ : C.T ⧸ U → ℂ := Quotient.lift g fun a b hab => by
    have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    rw [← hg a (a⁻¹ * b) hab', mul_inv_cancel_left]
  have hĝ (t : C.T) : ĝ (t : C.T ⧸ U) = g t := rfl
  have : SecondCountableTopology C.T := IsEmbedding.subtypeVal.secondCountableTopology
  have : Countable (C.T ⧸ U) := countable_quotient_of_isOpen C.torusLevel.openSubgroup.isOpen
  have : C.torusHaar.IsMulLeftInvariant := by unfold torusHaar; infer_instance
  refine integrable_of_quotient _ C.torusLevel.openSubgroup.isOpen C.torusHaar_level hĝ ?_
  obtain ⟨s, -, hcov⟩ := hX.elim_nhds_subcover (fun x => {y : C.G | x⁻¹ * y ∈ C.K.subgroup})
    fun x _ => by
      refine (C.K.openSubgroup.isOpen.preimage (by fun_prop : Continuous fun y : C.G => x⁻¹ * y)).mem_nhds ?_
      show x⁻¹ * x ∈ C.K.subgroup
      rw [inv_mul_cancel]
      exact C.K.subgroup.one_mem
  let Q (x : C.G) : Set (C.T ⧸ U) := {q | ∃ t : C.T, ∃ u : C.N,
    (t : C.T ⧸ U) = q ∧ x⁻¹ * (t.val * u.val) ∈ C.K.subgroup}
  have hQ (x : C.G) : (Q x).Subsingleton := by
    rintro _ ⟨t, u, rfl, h⟩ _ ⟨t', u', rfl, h'⟩
    have h2 := C.K.subgroup.mul_mem (C.K.subgroup.inv_mem h) h'
    have e : (x⁻¹ * (t.val * u.val))⁻¹ * (x⁻¹ * (t'.val * u'.val)) =
        u.val⁻¹ * (t⁻¹ * t').val * u'.val := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [e] at h2
    exact QuotientGroup.eq.mpr (C.mem_K_of_mul_mem_K (C.N.inv_mem u.property) u'.property _ h2)
  have hfin := s.finite_toSet.biUnion fun x _ => (hQ x).finite
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun q hq => ?_
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Set.Finite.mem_toFinset] at hq
  change g t = 0
  by_contra ht
  obtain ⟨u, hu⟩ := hs t ht
  obtain ⟨x, hx, hxu⟩ := Set.mem_iUnion₂.mp (hcov hu)
  exact hq (Set.mem_biUnion hx ⟨t, u, rfl, hxu⟩)

private theorem leviBorelModulusChar_mul_level (t k : C.T) (hk : k ∈ C.torusLevel.subgroup) :
    C.leviBorelModulusChar P (t * k) = C.leviBorelModulusChar P t := by
  have hpre : C.leviBorelConj P k ⁻¹' ((C.leviBorelRadicalLevel P).subgroup : Set _) =
      (C.leviBorelRadicalLevel P).subgroup := by
    ext u
    change k.val * u.val * k.val⁻¹ ∈ C.K.subgroup ↔ u.val ∈ C.K.subgroup
    exact Set.ext_iff.mp (C.torusConj_preimage_radicalLevel (k := k) hk) ⟨u.val, u.property.1⟩
  have h := mulEquivHaarChar_smul_preimage (C.leviBorelRadicalVolume P) (C.leviBorelConj P k)
    (X := ((C.leviBorelRadicalLevel P).subgroup : Set _))
  have hvol : C.leviBorelRadicalVolume P ((C.leviBorelRadicalLevel P).subgroup : Set _) = 1 :=
    Measure.haarMeasure_self
  rw [hpre, hvol] at h
  have h1 : mulEquivHaarChar (C.leviBorelConj P k) = 1 := ENNReal.coe_eq_one.mp (by simpa using h)
  have he : C.leviBorelConj P (t * k) = (C.leviBorelConj P k).trans (C.leviBorelConj P t) := by
    refine ContinuousMulEquiv.ext fun u => Subtype.ext ?_
    change (t * k).val * u.val * (t * k).val⁻¹ = t.val * (k.val * u.val * k.val⁻¹) * t.val⁻¹
    rw [Subgroup.coe_mul]
    group
  unfold leviBorelModulusChar
  rw [he, mulEquivHaarChar_trans, h1, one_mul]

section Integral

variable {H : Type*} [Group H] [TopologicalSpace H] (K : Subgroup H)
  (U : Subgroup C.G) (hU : U ≤ C.N) (hc : IsClosed (U : Set C.G))
  (μ : Measure U) [IsFiniteMeasureOnCompacts μ] (e : H →* C.G) (he : IsEmbedding e)
  (x : C.T → U → H) (hx : ∀ t u, e (x t u) = t.val * u.val)
  (hleft : ∀ k ∈ C.torusLevel.subgroup, ∃ l : K, e l.val = k.val)
  (δ : C.T → ℝ≥0) (hδ : ∀ t k, k ∈ C.torusLevel.subgroup → δ (t * k) = δ t)
  (χ : C.UnramifiedCharacter)

private def weightedIntegral (f : SchwartzBruhat H) (t : C.T) : ℂ :=
  (∫ u, f (x t u) ∂μ) * (χ.val t : ℂ) * (Real.sqrt (δ t) : ℝ)

omit [T2Space S] [NeZero n] in
include he hx hc in
private theorem integrable_inner (f : SchwartzBruhat H) (t : C.T) :
    Integrable (fun u => f (x t u)) μ := by
  have h : IsClosedEmbedding (x t) := by
    apply IsClosedEmbedding.of_comp he
    rw [show e ∘ x t = fun u : U => t.val * u.val from funext (hx t)]
    exact (Homeomorph.mulLeft t.val).isClosedEmbedding.comp ⟨IsEmbedding.subtypeVal, by simpa using hc⟩
  exact (f.continuous.comp h.continuous).integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_isClosedEmbedding h)

omit [IsFiniteMeasureOnCompacts μ] in
include hU he hx hleft hδ in
private theorem integrable_outer (f : Hecke.TestFunction.biInvariant K K) :
    Integrable (C.weightedIntegral U μ x δ χ f.val) C.torusHaar := by
  refine C.integrable_of_torus_support _ ?_ (e '' tsupport (f.val : H → ℂ))
    (f.val.hasCompactSupport.image he.continuous) ?_
  · intro t k hk
    obtain ⟨l, hl⟩ := hleft k hk
    have heq (u : U) : x (t * k) u = l.val * x t u := by
      apply he.injective
      rw [hx, map_mul, hl, hx, Subgroup.coe_mul, (C.torus_commute t k).eq, mul_assoc]
    have heq' (u : U) : f.val (x (t * k) u) = f.val (x t u) :=
      (congrArg (fun y => f.val y) (heq u)).trans (f.property.1 l _)
    simp only [weightedIntegral, heq', hδ t k hk, map_mul, χ.property k hk, mul_one]
  · intro t ht
    obtain ⟨u, hu⟩ : ∃ u : U, f.val (x t u) ≠ 0 := by
      by_contra! h
      exact ht (by simp only [weightedIntegral, h, integral_zero, zero_mul])
    exact ⟨⟨u.val, hU u.property⟩, x t u, subset_tsupport _ hu, hx t u⟩

private def satakeIntegralLinear (hU : U ≤ C.N) (hc : IsClosed (U : Set C.G))
    (he : IsEmbedding e) (hx : ∀ t u, e (x t u) = t.val * u.val)
    (hleft : ∀ k ∈ C.torusLevel.subgroup, ∃ l : K, e l.val = k.val)
    (hδ : ∀ t k, k ∈ C.torusLevel.subgroup → δ (t * k) = δ t) : Hecke.TestFunction.biInvariant K K →ₗ[ℂ] ℂ where
  toFun f := ∫ t, C.weightedIntegral U μ x δ χ f.val t ∂C.torusHaar
  map_add' f g := by
    rw [← integral_add (C.integrable_outer K U hU μ e he x hx hleft δ hδ χ f)
      (C.integrable_outer K U hU μ e he x hx hleft δ hδ χ g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    unfold weightedIntegral
    change (∫ u, f.val (x t u) + g.val (x t u) ∂μ) * _ * _ = _
    rw [integral_add (C.integrable_inner U hc μ e he x hx f.val t)
      (C.integrable_inner U hc μ e he x hx g.val t), add_mul, add_mul]
  map_smul' c f := by
    change _ = c * ∫ t, C.weightedIntegral U μ x δ χ f.val t ∂C.torusHaar
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    unfold weightedIntegral
    change (∫ u, c * f.val (x t u) ∂μ) * _ * _ = _
    simp only [integral_const_mul, mul_assoc]

end Integral

/-- The Satake integral as a linear functional on the hyperspecial corner. -/
def satakeLinear (χ : C.UnramifiedCharacter) :
    Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup →ₗ[ℂ] ℂ :=
  C.satakeIntegralLinear C.K.subgroup C.N C.radicalHaar (MonoidHom.id C.G)
    (fun t u => t.val * u.val) C.borelModulus χ le_rfl C.isClosed_coe_N IsEmbedding.id
    (fun _ _ => rfl) (fun k hk => ⟨⟨k.val, hk⟩, rfl⟩)
    (fun t _ hk => C.borelModulus_mul_of_mem_K t hk)

/-- The Levi Satake integral as a linear functional on the Levi corner. -/
def leviSatakeLinear (χ : C.UnramifiedCharacter) :
    Hecke.TestFunction.biInvariant (C.leviLevel P).subgroup (C.leviLevel P).subgroup →ₗ[ℂ] ℂ :=
  C.satakeIntegralLinear (C.leviLevel P).subgroup (C.leviBorelRadical P)
    (C.leviBorelRadicalVolume P) (C.standardLevi P).subtype
    (fun t u => ⟨t.val * u.val, (C.standardLevi P).mul_mem
      (C.torus_le_standardLevi P t.property) u.property.2⟩)
    (C.leviBorelModulusChar P) χ (fun _ h => h.1) (C.isClosed_coe_leviBorelRadical P)
    IsEmbedding.subtypeVal (fun _ _ => rfl)
    (fun k hk => ⟨⟨⟨k.val, C.torus_le_standardLevi P k.property⟩, hk⟩, rfl⟩)
    (C.leviBorelModulusChar_mul_level P)

private theorem eq_sum_of_linear {H : Type*} [Group H] [TopologicalSpace H] (K : Subgroup H)
    (l : Hecke.TestFunction.biInvariant K K →ₗ[ℂ] ℂ) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (f : ι → SchwartzBruhat H)
    (hf : ∀ i, f i ∈ Hecke.TestFunction.biInvariant K K) :
    l ⟨∑ i, c i • f i, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hf i))⟩ =
      ∑ i, c i * l ⟨f i, hf i⟩ := by
  let a (i) : Hecke.TestFunction.biInvariant K K := ⟨f i, hf i⟩
  have he : (∑ i, c i • a i).val = ∑ i, c i • f i := by
    change (Hecke.TestFunction.biInvariant K K).subtype (∑ i, c i • a i) = _
    rw [map_sum]
    rfl
  exact (congrArg l (Subtype.ext he.symm)).trans (by simp only [map_sum, map_smul, smul_eq_mul]; rfl)

theorem satakeTransform_sum (χ : C.UnramifiedCharacter) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (f : ι → SchwartzBruhat C.G)
    (hf : ∀ i, f i ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup) :
    C.satakeTransform (∑ i, c i • f i) χ.val = ∑ i, c i * C.satakeTransform (f i) χ.val :=
  eq_sum_of_linear _ (C.satakeLinear χ) c f hf

theorem leviSatakeTransform_sum (χ : C.UnramifiedCharacter) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (f : ι → SchwartzBruhat (C.standardLevi P))
    (hf : ∀ i, f i ∈ Hecke.TestFunction.biInvariant (C.leviLevel P).subgroup (C.leviLevel P).subgroup) :
    C.leviSatakeTransform P (∑ i, c i • f i) χ.val =
      ∑ i, c i * C.leviSatakeTransform P (f i) χ.val :=
  eq_sum_of_linear _ (C.leviSatakeLinear P χ) c f hf

end Langlands.BaseChange.Unitary.SimilitudeModel
