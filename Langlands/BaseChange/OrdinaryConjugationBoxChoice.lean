import Langlands.BaseChange.OrdinaryWeylOrbitBox
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.Group.GL.LocalFieldTopology

/-! # Conjugation boxes at a regular torus point -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.WeylTorus

open Langlands.JacquetLanglands Langlands.QuotientIntegration MeasureTheory Set _root_.Topology
open scoped NNReal ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- At a regular point `t₀` of a rational maximal torus there are a compact open
subgroup `K` in the kernel of a locally constant character and an open torus
neighbourhood `W` of `t₀` with the following properties. `W` meets each
conjugacy class at most once, the discriminant weight is constant on `W`, the
conjugation box of `W` lies in a given neighbourhood of `t₀`, and every open
`B ⊆ W` has an open conjugation box whose Haar measure is the product of the
weight, the mass of the image of `K` in `T \ GL_n(F)` and the torus mass of `B`. -/
theorem exists_conjugationBox_neighbourhood (T : WeylTorus F n) (t₀ : T.regularPoints)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] [μ.Regular]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.Regular] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)) (hν : IsCompatible T.val μ μT ν)
    (ω : GeneralLinear n F →* Circle) (hω : IsLocallyConstant fun x => (ω x : ℂ))
    {U : Set (GeneralLinear n F)} (hU : IsOpen U) (ht₀ : t₀.val.val ∈ U) :
    ∃ (K : OpenSubgroup (GeneralLinear n F)) (W : Set T.regularPoints),
      IsCompact (K : Set (GeneralLinear n F)) ∧ (∀ k ∈ K, ω k = 1) ∧ IsOpen W ∧ t₀ ∈ W ∧
      (∀ a ∈ W, ∀ b ∈ W, IsConj a.val.val b.val.val → a = b) ∧
      (∀ t ∈ W, T.discriminantWeight t = T.discriminantWeight t₀) ∧
      conjugationBox K.toSubgroup ((fun t : T.regularPoints => t.val.val) '' W) ⊆ U ∧
      ∀ B ⊆ W, IsOpen B →
        IsOpen (conjugationBox K.toSubgroup ((fun t : T.regularPoints => t.val.val) '' B)) ∧
        μ (conjugationBox K.toSubgroup ((fun t : T.regularPoints => t.val.val) '' B)) =
          (T.discriminantWeight t₀ : ℝ≥0∞) * (μ (K : Set (GeneralLinear n F)) /
            μT {h | (h : GeneralLinear n F) ∈ K} * μT.comap Subtype.val B) := by
  let : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  let G := GeneralLinear n F
  -- A torus slice meeting each class once.
  obtain ⟨W₁, ht₁, hW₁, hinj⟩ := T.exists_isOpen_regularPoint_conjugacy_injective t₀
  -- A Weyl chart at the base point of the quotient and `t₀`.
  obtain ⟨V, hxV, hVo, hemb, hmap⟩ :=
    ordinaryWeylHaarLocalPushforwards F n μ T μT ν hν (leftQuotientMap T.val 1, t₀)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hVo.mem_nhds hxV)
  -- Constant discriminant weight.
  have hWt : IsOpen {t : T.regularPoints | T.discriminantWeight t = T.discriminantWeight t₀} :=
    (T.isLocallyConstant_discriminantWeight T.weylDiscriminant_ne_zero).isOpen_fiber _
  -- The conjugation map at `(1, t₀)`.
  let c : G × T.regularPoints → G := fun p => p.1⁻¹ * p.2.val.val * p.1
  have hc : Continuous c :=
    ((continuous_fst.inv.mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).mul
        continuous_fst)
  have hcU : c ⁻¹' U ∈ 𝓝 ((1 : G), t₀) := by
    apply hc.continuousAt.preimage_mem_nhds
    have h1 : c ((1 : G), t₀) = t₀.val.val := by
      change (1 : G)⁻¹ * t₀.val.val * 1 = t₀.val.val
      rw [inv_one, one_mul, mul_one]
    rw [h1]
    exact hU.mem_nhds ht₀
  obtain ⟨u', hu', v', hv', huv'⟩ := mem_nhds_prod_iff.mp hcU
  -- The compact open subgroup.
  have hker : {x : G | (ω x : ℂ) = 1} ∈ 𝓝 (1 : G) := by
    apply (hω.isOpen_fiber 1).mem_nhds
    change ((ω 1 : Circle) : ℂ) = 1
    rw [map_one, Circle.coe_one]
  have hq : leftQuotientMap T.val ⁻¹' u ∈ 𝓝 (1 : G) :=
    (leftQuotient_isOpenQuotientMap T.val).continuous.continuousAt.preimage_mem_nhds hu
  obtain ⟨K, hKc, hKsub⟩ := LocalFieldTopology.generalLinear_compactOpen F n
    ({x : G | (ω x : ℂ) = 1} ∩ leftQuotientMap T.val ⁻¹' u ∩ u')
    (Filter.inter_mem (Filter.inter_mem hker hq) hu')
  -- The torus neighbourhood.
  obtain ⟨v₀, hv₀v, hv₀o, ht₀v⟩ := mem_nhds_iff.mp hv
  obtain ⟨v₁, hv₁v, hv₁o, ht₁v⟩ := mem_nhds_iff.mp hv'
  let W := W₁ ∩ {t : T.regularPoints | T.discriminantWeight t = T.discriminantWeight t₀} ∩
    v₀ ∩ v₁
  have hWo : IsOpen W := ((hW₁.inter hWt).inter hv₀o).inter hv₁o
  have htW : t₀ ∈ W := ⟨⟨⟨ht₁, rfl⟩, ht₀v⟩, ht₁v⟩
  refine ⟨K, W, hKc, fun k hk => ?_, hWo, htW, ?_, fun t ht => ht.1.1.2, ?_, ?_⟩
  · have h : ((ω k : Circle) : ℂ) = 1 := (hKsub hk).1.1
    exact Circle.coe_eq_one.mp h
  · intro a ha b hb hab
    exact hinj a ha.1.1.1 b hb.1.1.1 hab
  · rintro x ⟨k, hk, _, ⟨t, ht, rfl⟩, rfl⟩
    exact huv' (mk_mem_prod (hKsub hk).2 (hv₁v ht.2))
  · intro B hBW hBo
    have hsub : (leftQuotientMap T.val '' (K : Set G)) ×ˢ B ⊆ V := by
      rintro ⟨q, t⟩ ⟨⟨k, hk, rfl⟩, ht⟩
      exact huv (mk_mem_prod (hKsub hk).1.2 (hv₀v (hBW ht).1.2))
    exact T.measure_conjugationBox μ μT ν hν hemb hmap K hKc hBo hsub _
      (fun t ht => (hBW ht).1.1.2)

end Langlands.BaseChange.WeylTorus
