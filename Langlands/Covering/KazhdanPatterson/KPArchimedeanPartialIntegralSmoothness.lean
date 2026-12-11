import Langlands.Covering.GenuineArchimedeanIntegral
import Langlands.Covering.KazhdanPatterson.KPStarSectionIntegralMajorant
import Langlands.Global.AdelicCoordinateExhaustion

/-! # Smoothness after integration at a subset of the infinite places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open PrimitiveAdelicHeight IwasawaWeightPlaceFactorization FiniteCompletionSphericalWeight
open AdelicCoordinateExhaustion
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v w

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}

local notation "r" => (m + 1)

private theorem finiteComponent_eq_one_of_finite_eq_one (q : FinitePlace K) {g : AdelicGL K r}
    (hg : AdelicGL.finite K r g = 1) : finiteComponent q g = 1 := by
  change Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom (FiniteCompletion K) q)
    (AdelicGL.finite K r g) = 1
  rw [hg, map_one]

/-- Every compact set of adelic matrices is integral outside a common finite set. -/
theorem exists_isIntegralOutside_of_isCompact {C : Set (AdelicGL K r)} (hC : IsCompact C) :
    ∃ S : Finset (FinitePlace K), ∀ g ∈ C, IsIntegralOutside S g := by
  let J := (Fin r × Fin r) ⊕ (Fin r × Fin r)
  let entries (g : AdelicGL K r) : J → Adeles K
    | .inl (i, j) => g i j
    | .inr (i, j) => g⁻¹ i j
  have hentry (i j : Fin r) : Continuous (fun g : AdelicGL K r => g i j) :=
    (continuous_apply_apply i j).comp
      (Units.continuous_val : Continuous (fun g : AdelicGL K r => g.val))
  have hEntries : Continuous entries := by
    apply continuous_pi
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact hentry i j
    · exact (hentry i j).comp continuous_inv
  let V (S : Finset (FinitePlace K)) := entries ⁻¹' integralOutside J S
  have hOpen (S : Finset (FinitePlace K)) : IsOpen (V S) := by
    have hopen : IsOpen {a : FiniteAdeles K | ∀ q, q ∉ S → a q ∈ q.adicCompletionIntegers K} :=
      RestrictedProduct.isOpen_forall_imp_mem (fun q => Valued.isOpen_valuationSubring _)
    have hV : V S = ⋂ j : J, (fun g : AdelicGL K r => (entries g j).2) ⁻¹'
        {a : FiniteAdeles K | ∀ q, q ∉ S → a q ∈ q.adicCompletionIntegers K} := by
      ext g
      simp only [V, mem_preimage, mem_iInter, mem_ofPred_eq, mem_integralOutside_iff]
      exact ⟨fun h j q hq => h q hq j, fun h q hq j => h j q hq⟩
    rw [hV]
    exact isOpen_iInter_of_finite fun j => hopen.preimage
      (continuous_snd.comp ((continuous_apply j).comp hEntries))
  obtain ⟨S, hS⟩ := hC.elim_directed_cover V hOpen (fun g _ => by
    obtain ⟨S, hS⟩ := exists_mem_integralOutside (entries g)
    exact mem_iUnion.mpr ⟨S, hS⟩) (fun S T =>
      ⟨S ∪ T, fun _ hg => integralOutside_mono Finset.subset_union_left hg,
        fun _ hg => integralOutside_mono Finset.subset_union_right hg⟩)
  refine ⟨S, fun g hg q hq => (mem_integralGL_iff q).mpr ⟨?_, ?_⟩⟩
  · intro i j
    exact hS hg q hq (Sum.inl (i, j))
  · intro i j
    have hinv : finiteComponent q g⁻¹ = (finiteComponent q g)⁻¹ := map_inv _ _
    rw [← hinv]
    exact hS hg q hq (Sum.inr (i, j))

section EnvelopingDerivatives

variable {r' : ℕ} {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r'} {σ : RationalGL K r' →* E}
  (U : UnipotentLiftFamily p σ) {M : Subgroup E} {hM : M ≤ borelPreimage p} {ω : M →* ℂˣ}

/-- The enveloping derivatives of a smooth Borel-induced section have the
same inducing character. -/
theorem borelInducedFunctions_envelopingDerivative (hp : IsLocalHomeomorph p)
    (X : ArchimedeanGL.EnvelopingAlgebra K r') {f : E → ℂ}
    (hf : f ∈ borelInducedFunctions p U M hM ω) :
    envelopingDerivative p X f ∈ borelInducedFunctions p U M hM ω := by
  obtain ⟨_, hsm, hlevel, htor, hunip⟩ := (mem_borelInducedFunctions p U M hM ω f).mp hf
  obtain ⟨hc, hs, hl⟩ := adelicCoverEnvelopingDerivativePreservation K r' E p hp f hsm hlevel X
  refine (mem_borelInducedFunctions p U M hM ω _).mpr ⟨hc, hs, hl, ?_, ?_⟩
  · intro z g
    exact envelopingDerivative_left_mul hp.isOpenMap hsm X _ _ (htor z) g
  · intro a b hab x g
    simpa only [one_mul] using envelopingDerivative_left_mul hp.isOpenMap hsm X (U.lift hab x) 1
      (fun z => by rw [one_mul]; exact hunip hab x z) g

end EnvelopingDerivatives

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (c : ℤ)
  (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "M" => kpPowerCenterPreimage D c
local notation "mB" => kpPowerCenterPreimage_le_borelPreimage D c

set_option quotPrecheck true

private local instance : TopologicalSpace E := D.adelicTopology

/-- Partial archimedean integration is smooth if the spherical weight of
the purely archimedean arguments is integrable. -/
def KPArchimedeanPartialIntegralSmoothnessStatement : Prop :=
  ∀ (ε : A →* ℂˣ) (ω : M →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  ∀ f ∈ borelInducedFunctions p U M mB ω,
  ∀ (Ω : Type w) [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) (a : Ω → E), Continuous a →
    (∀ x, AdelicGL.finite K r (p (a x)) = 1) →
    Integrable (fun x => iwasawaWeight K r (fun i => l i + borelRho r i) (p (a x))) μ →
    IsArchimedeanSmooth p (integralLeftTranslations a μ f)

set_option maxHeartbeats 1300000 in
theorem kpArchimedeanPartialIntegralSmoothness :
    KPArchimedeanPartialIntegralSmoothnessStatement.{u, v, w} D hA hOpen hπ c σ hσ := by
  intro ε ω l hω hl f hf Ω _ _ _ μ a ha hfin hint
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hStar : IsKPStarCharacter D c σ M le_rfl ω ω := ⟨hω.1, fun _ => rfl, hω.2.2⟩
  let s (i : Fin r) := l i + borelRho r i
  have hsec (X : ArchimedeanGL.EnvelopingAlgebra K r) :=
    borelInducedFunctions_envelopingDerivative U hp X hf
  refine archimedeanSmooth_integral_of_dominated_envelopingDerivatives a hp hf.2.1 ?_ ?_
  · intro X e
    exact ((hsec X).1.comp (ha.mul continuous_const)).aestronglyMeasurable
  · intro X C hC
    obtain ⟨S, hS⟩ := exists_isIntegralOutside_of_isCompact (hC.image hp.continuous)
    obtain ⟨B, hB, hbound⟩ := kpStarSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ
      (H := M) (ω := ω) (ω' := ω) (l := l) le_rfl mB hl hStar (hsec X) S
    obtain ⟨T, _, hT⟩ := exists_iwasawaWeight_mul_le_of_isCompact K r s
      (hC.image hp.continuous)
    refine ⟨fun x => (B * T) * iwasawaWeight K r s (p (a x)), hint.const_mul _, ?_⟩
    intro x e he
    have hpe := mem_image_of_mem p he
    have hi : IsIntegralOutside S (p (a x * e)) := by
      intro q hq
      rw [map_mul, finiteComponent_mul, finiteComponent_eq_one_of_finite_eq_one q (hfin x), one_mul]
      exact hS _ hpe q hq
    calc
      ‖envelopingDerivative p X f (a x * e)‖ ≤ B * iwasawaWeight K r s (p (a x * e)) :=
        hbound _ hi
      _ ≤ B * (T * iwasawaWeight K r s (p (a x))) := by
        rw [map_mul]
        exact mul_le_mul_of_nonneg_left (hT _ _ hpe) hB.le
      _ = (B * T) * iwasawaWeight K r s (p (a x)) := (mul_assoc _ _ _).symm

end Langlands.KazhdanPatterson
