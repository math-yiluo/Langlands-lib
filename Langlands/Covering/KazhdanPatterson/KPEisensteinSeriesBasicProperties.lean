import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Global.AdelicGLTopology
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Basic transformation and continuity properties of the Kazhdan–Patterson series -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open NumberField
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Topology

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  {ε : A →* ℂˣ} {f : D.cocycle.Extension → ℂ}

/-- Every Eisenstein summand has the coefficient law of the section, since the coefficients
commute with the rational lifts. -/
theorem kpEisensteinSeries_isGenuine (hf : IsGenuine (inl D.cocycle) ε f) :
    IsGenuine (inl D.cocycle) ε (kpEisensteinSeries D σ f) := by
  intro a g
  unfold kpEisensteinSeries genuineEisensteinSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  rw [← mul_assoc, ← kpNumberFieldAdelicProjection_ker_commute D (inl D.cocycle a)
    (kpNumberFieldAdelicProjection_inl D a) (σ (Quotient.out γ)), mul_assoc, hf]

variable
  (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {ω : kpPowerCenterPreimage D c →* ℂˣ}

/-- The torus covariance of an inducing section restricts to its genuine coefficient law. -/
theorem kpEisensteinSection_isGenuine (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    IsGenuine (inl D.cocycle) ε f := by
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have htor := ((mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1).2.2.2.1
  intro a e
  let m : kpPowerCenterPreimage D c := ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D c a⟩
  let mB : borelPreimage p := ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩
  have hm : p.subgroupComap _ mB = 1 := Subtype.ext (kpNumberFieldAdelicProjection_inl D a)
  have hmod : borelHalfModulus p mB = 1 := by
    change (parabolicHalfCharacter K (BlockShape.singletons r)).toMonoidHom
      (p.subgroupComap _ mB) = 1
    rw [hm, map_one]
  change f ((m : D.cocycle.Extension) * e) = _
  rw [htor m e, show ω m = ε a from hω.2.1 a, show
    borelHalfModulus p ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩ = 1 from hmod]
  simp

/-- Translating the Eisenstein series by a rational matrix reindexes its Borel cosets. -/
theorem kpEisensteinSeries_isRationalInvariant
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    IsRationalInvariant σ (kpEisensteinSeries D σ f) := by
  intro γ g
  exact genuineEisensteinSeries_rational_mul (s := σ) (B := BlockShape.singletons r)
    (kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf) γ g

/-- The finite-level neighbourhood of a section works for the Eisenstein series. -/
theorem kpEisensteinSeries_hasFiniteLevel
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    letI := D.adelicTopology
    HasFiniteLevel (kpNumberFieldAdelicProjection D) (kpEisensteinSeries D σ f) := by
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hfinite :=
    ((mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1).2.2.1
  filter_upwards [hfinite] with y hy
  intro hyInf g
  unfold kpEisensteinSeries genuineEisensteinSeries
  exact tsum_congr fun γ => by rw [← mul_assoc, hy hyInf]

/-- A compact-uniform summable majorant makes the Eisenstein series continuous. -/
theorem kpEisensteinSeries_continuous
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (hb : ∀ C : Set D.cocycle.Extension, @IsCompact _ D.adelicTopology C →
      ∃ b : RationalParabolicCosets K (BlockShape.singletons r) → ℝ, Summable b ∧
        ∀ γ, ∀ g ∈ C, ‖f (σ (Quotient.out γ) * g)‖ ≤ b γ) :
    @Continuous _ _ D.adelicTopology _ (kpEisensteinSeries D σ f) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hcont := ((mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1).1
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨O, hO, hEmb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hp g
  let : LocallyCompactSpace O := hEmb.locallyCompactSpace
  let gO : O := ⟨g, mem_of_mem_nhds hO⟩
  obtain ⟨C₀, hC₀, hgC₀⟩ := exists_compact_mem_nhds gO
  let C : Set D.cocycle.Extension := Subtype.val '' C₀
  have hgC : C ∈ 𝓝 g := by
    rw [← nhdsWithin_eq_nhds.mpr hO]
    exact mem_nhds_subtype_iff_nhdsWithin.mp hgC₀
  obtain ⟨b, hbs, hbound⟩ := hb C (hC₀.image continuous_subtype_val)
  have hterm : ∀ γ : RationalParabolicCosets K (BlockShape.singletons r),
      Continuous fun x => f (σ (Quotient.out γ) * x) :=
    fun _ => hcont.comp (continuous_const.mul continuous_id)
  have hsum : ContinuousOn (kpEisensteinSeries D σ f) C :=
    continuousOn_tsum (fun γ => (hterm γ).continuousOn) hbs hbound
  exact hsum.continuousAt hgC

end Langlands.KazhdanPatterson
