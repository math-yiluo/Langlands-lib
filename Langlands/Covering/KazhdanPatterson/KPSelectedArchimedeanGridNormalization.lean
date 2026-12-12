import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialJetNormalization
import Langlands.Covering.KazhdanPatterson.KPSelectedArchimedeanGridProduct
import Langlands.Covering.KazhdanPatterson.KPStarSelectedGridContinuation

/-! # Holomorphic continuation of the selected archimedean grid kernel -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

namespace Langlands.KazhdanPatterson

open Filter NumberField Set TopologicalSpace _root_.MeasureTheory
open Langlands.Analysis Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor.Archimedean
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical ContDiff Manifold RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}
  {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (hA : ∀ a : A, a ^ n = 1)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (c : ℤ) (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "IR(" w ")" => ↥(permutationInversions r w)
local notation "VR" => {v : NumberField.InfinitePlace K // v.IsReal}
local notation "VC" => {v : NumberField.InfinitePlace K // v.IsComplex}
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "mB" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "H" => Fin r → ℂ
local notation "Arch" => (Finset.univ : Finset I)
local notation "S∞" => kpArchimedeanPlaces K

set_option quotPrecheck true

omit [NeZero n] in
/-- The selected denominator is the product over all archimedean places and input inversions. -/
theorem kpPartialArchimedeanGammaProduct_univ_const (w : W) (χ : Fin r → Fin r → HeckeCharacter K)
    (dR : IR(w) → VR → RealCharacterData) (dC : IR(w) → VC → ComplexCharacterData)
    (hR : ∀ i q, IsRealCharacterPresentation q.2 ((χ i.val.1 i.val.2).infiniteComponent q.1) (dR i q))
    (hC : ∀ i q, IsComplexCharacterPresentation q.2 ((χ i.val.1 i.val.2).infiniteComponent q.1) (dC i q))
    (ν : H) :
    kpPartialArchimedeanGammaProduct (kpArchimedeanHeckeRootFactor n χ) Arch (fun _ => w) ν =
      kpSelectedArchimedeanDenominator (n := n) w dR dC ν := by
  unfold kpPartialArchimedeanGammaProduct kpSelectedArchimedeanDenominator
  rw [Finset.prod_comm, ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun q _ => kpArchimedeanHeckeRootFactor_real_eq n χ q i.val.1 i.val.2 _ (hR i q) ν
  · exact Finset.prod_congr rfl fun q _ => kpArchimedeanHeckeRootFactor_complex_eq n χ q i.val.1 i.val.2 _ (hC i q) ν

private local instance : TopologicalSpace E := D.adelicTopology

/-- The induced flat grid section yields continuation of the normalized grid kernel. -/
def KPSelectedArchimedeanGridNormalizationStatement : Prop :=
  have := ‹∀ q, IsTopologicalGroup (D.localCocycle q).Extension›
  (primitiveRoots n K).Nonempty →
  (∀ v : VC, ∃ s : GeneralLinear r ℂ →* E, Continuous s ∧
    ∀ x, p (s x) = (P (Sum.inr v : I)).inclusion r x) →
  ∀ (ε : A →* ℂˣ) (ξ : M →* ℂˣ) (l : Fin r → ℝ) (χ : Fin r → Fin r → HeckeCharacter K),
    IsKPEisensteinCharacter D c σ ε ξ → IsKPEisensteinExponent D c ξ l →
    (∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ξ i j (χ i j)) →
    ∀ (S : Finset (Langlands.Global.FinitePlace K)) (f : E → ℂ) (w : W) (a x : D.RestrictedLocalCovers),
      p (D.coverMap a) = permutation r (Adeles K) w⁻¹ →
      ∀ z : ∀ q : S, (D.localCocycle (.inl q.val)).Extension,
        Whittaker.rightTranslation ℂ E (D.coverMap (kpSelectedFiniteGridLift D S z)) f ∈
          borelInducedFunctions p U M mB ξ → HasKPSelectedArchimedeanGridContinuation D hA S l χ w f a x z

include σ hσ in
theorem kpSelectedArchimedeanGridNormalization : KPSelectedArchimedeanGridNormalizationStatement D hA hOpen hπ c σ hσ := by
  intro hζ hs ε ξ l χ hξ hl hχ S f w a x ha z hf dR dC hR hC
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  let f₀ := Whittaker.rightTranslation ℂ E (D.coverMap (kpSelectedFiniteGridLift D S z)) f
  let b := kpSelectedGridWeylLift D w a ha
  let g := D.coverMap (D.restrictIn S∞ x)
  have hg : AdelicGL.finite K r (p g) = 1 := finite_projection_kpSelectedArchimedeanGridRight D x
  have hb (q : I) (_ : q ∈ Arch) := projection_kpSelectedGridWeylLift D w a ha q
  have hJ := kpPartialArchimedeanJetNormalization D hA hOpen hπ c σ hσ hζ hs ε ξ l χ hξ hl hχ
    f₀ hf Arch (fun _ => w) b hb
  let X := Fin 0 → ℝ
  let L : Compacts X := ⟨univ, Set.finite_univ.isCompact⟩
  let B : X → E := fun _ => 1
  let η : X → ℂ := fun _ => 1
  have hB : IsKPArchimedeanJetChart D B := IsKPArchimedeanJetChart.const D (by rw [map_one, map_one])
  obtain ⟨J, hJD, hJV⟩ := hJ X L 0 g B η hg hB contDiff_const (fun _ hx => (hx trivial).elim)
  let ev := compactTestJetEval (F := ℂ) L 0 (0 : X)
  let C (ν : H) := ev (J ν)
  refine ⟨0, C, ev.differentiable.comp_differentiableOn hJD, ?_⟩
  intro ν hν _
  let F₀ := flatBorelFamily p f₀ ν
  let F (y : KPPartialArchimedeanInversionCoordinates Arch (fun _ => w)) :=
    F₀ (kpPartialArchimedeanInversionArgument D hA Arch (fun _ => w) b y * g)
  let G := kpSelectedArchimedeanGridKernel D hA S f ν w a x z
  let μ := kpPartialArchimedeanInversionMeasure Arch (fun _ => w)
  let μG := kpSelectedArchimedeanGridMeasure (K := K) w
  let e := kpSelectedArchimedeanGridProductCoordinates (K := K) w
  have he := measurePreserving_kpSelectedArchimedeanGridProductCoordinates (K := K) w
  have hG (y : _) : G y = F (e y) := kpSelectedArchimedeanGridKernel_eq_partial D hA S f ν w a x ha z y
  have hfν := flatBorelFamily_mem_kpPowerCenterInducedFunctions D c hOpen hπ hA σ hσ hf ν
  obtain ⟨B₀, _, hB₀⟩ := kpPowerCenterInduced_archimedeanSphericalBound D hA hOpen hπ c σ hσ
    (hξ.twist D c hOpen hπ hσ ν) (hl.twist D c ν) hfν
  have hDom : IsKPEisensteinDominant (fun i => l i + (ν i).re) := hν
  have hlt (i j : Fin r) (h : i < j) : l j + (ν j).re < l i + (ν i).re := by
    have := hDom.one_lt_sub h
    linarith
  have hint : Integrable F μ := integrable_kpPartialArchimedeanInversionIntegrand D hA
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) (fun i => l i + (ν i).re)
    hlt hfν.1 hB₀ Arch (fun _ => w) b hb g hg
  have hIG : Integrable G μG := ((he.integrable_comp_emb e.measurableEmbedding).mpr hint).congr
    (ae_of_all _ fun y => (hG y).symm)
  have hEq : (∫ y, G y ∂μG) = ∫ y, F y ∂μ :=
    (integral_congr_ae (ae_of_all _ hG)).trans (he.integral_comp' F)
  refine ⟨hIG, ?_⟩
  change C ν = kpSelectedArchimedeanDenominator (n := n) w dR dC ν * ∫ y, G y ∂μG
  have hval := hJV ν hν (0 : X)
  change C ν = kpPartialArchimedeanGammaProduct (kpArchimedeanHeckeRootFactor n χ) Arch (fun _ => w) ν *
    (1 * kpPartialArchimedeanInversionIntegral D hA Arch (fun _ => w) b F₀ (1 * g)) at hval
  rw [hval, one_mul, one_mul, kpPartialArchimedeanGammaProduct_univ_const w χ dR dC hR hC ν, hEq]
  rfl

end Langlands.KazhdanPatterson
