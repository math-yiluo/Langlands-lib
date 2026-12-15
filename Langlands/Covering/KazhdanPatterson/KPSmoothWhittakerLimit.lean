import Langlands.Covering.KazhdanPatterson.KPSmoothEisensteinBounds
import Langlands.Covering.KazhdanPatterson.KPSmoothWhittakerIntegral
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueRationalInvariance
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit

/-! # The unshifted residue limit of the Whittaker coefficient on smooth sections -/

noncomputable section
open Filter MeasureTheory Set NumberField
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open scoped Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

set_option maxHeartbeats 1300000 in
/-- The Whittaker coefficient has local holomorphic representatives off divisors and
its normalization tends to the Whittaker coefficient of the prescribed residue. -/
theorem kpSmoothWhittakerLimit [Finite A] [CompactSpace (AdeleQuotient K)]
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ f ∈ 𝒮,
      Eis ν f = kpEisensteinSeries D σ (flatBorelFamily p f ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ)
    (θ : (E → ℂ) → E → ℂ) (hθ : IsKPExceptionalResidue D 𝒮 Λ Eis U θ)
    (f : E → ℂ) (hf : f ∈ 𝒮) (hθc : 0 < r → Continuous (θ f))
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) :
    let Wh := fun φ : E → ℂ =>
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ φ 1
    let V : Set (Fin r → ℂ) := {ν | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    let N := fun ν : Fin r → ℂ =>
      (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
        Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹
    RegularOffDivisors (fun z => Wh (Eis z f)) U ∧
      Tendsto (fun z => N z * Wh (Eis z f)) (𝓝[V] 0) (𝓝 (Wh (θ f))) := by
  intro Wh V N
  have hNe : NeBot (𝓝[V] 0) := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ (hmer f hf 1).2.1
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r
    have hN (z : Fin 0 → ℂ) : N z = 1 := by
      simp [N]
    have he (z : Fin 0 → ℂ) : Eis z f = θ f := by
      funext g
      refine tendsto_nhds_unique ?_ (hθ f hf g)
      change Tendsto (fun y => N y * Eis y f g) _ _
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun y => ?_)
      change Eis z f g = N y * Eis y f g
      rw [hN, one_mul, Subsingleton.elim y z]
    simp only [he, hN, one_mul]
    exact ⟨⟨continuousOn_const, fun _ => OffDivisorAt.of_forall fun y =>
      ⟨univ, isOpen_univ, mem_univ y, fun _ => Wh (θ f), differentiableOn_const _,
        fun _ _ => rfl⟩⟩, tendsto_const_nhds⟩
  have hTG := D.adelic_isTopologicalGroup hOpen
  have hWLC : WeaklyLocallyCompactSpace E :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  obtain ⟨hc, hb⟩ := kpSmoothEisensteinBounds D c hOpen hπ hA σ hσ hr hω hl Eis U hdom hmer
    V (fun _ hz => hz.1) N (fun a ha g => ⟨_, hθ a ha g⟩) f hf
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  -- The Whittaker coefficient of a continuous invariant function is its domain integral.
  have hW : ∀ φ : D.cocycle.Extension → ℂ, Continuous φ →
      (∀ (γ : RationalGL K r) (g : D.cocycle.Extension), φ (σ γ * g) = φ g) →
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ φ 1 =
        borelWhittakerDomainIntegral L ψ μ φ 1 := by
    intro φ hφc hφi
    exact borelWhittakerCoefficient_eq_patternIntegral _ L ψ hψ hψK φ μ hμ hLc hφc hL
      hLrat (fun x g => by rw [hLrat]; exact hφi _ g) 1
  have hWE : EqOn (fun z => Wh (Eis z f))
      (fun z => borelWhittakerDomainIntegral L ψ μ (Eis z f) 1) U :=
    fun z hz => hW _ (hc z hz) (kpEisensteinContinuation_rationalInvariant D c hOpen hπ hA σ hσ
      ω l Eis U hdom hmer hf hz)
  have hWR : Wh (θ f) = borelWhittakerDomainIntegral L ψ μ (θ f) 1 :=
    hW _ (hθc hr) (kpExceptionalResidueRationalInvariance D c hOpen hπ hA σ hσ ω l Eis U Λ
      hdom hmer hNe θ hθ f hf)
  obtain ⟨⟨hcont, hreg⟩, hlim⟩ := regularOffDivisors_whittakerDomain L hLc ψ hψ μ hμ
    (fun z => Eis z f) U V (fun _ hz => hz.1) N (θ f) (hmer f hf) (hθ f hf) hc hb 1
  refine ⟨⟨hcont.congr hWE, fun x => (hreg x).mono ?_⟩, ?_⟩
  · rintro y ⟨W, ho, hy, H, hd, he⟩
    exact ⟨W, ho, hy, H, hd, fun z hz => (he hz).trans (hWE hz.2).symm⟩
  · rw [hWR]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg (N z * ·) (hWE hz.1).symm

end Langlands.KazhdanPatterson
