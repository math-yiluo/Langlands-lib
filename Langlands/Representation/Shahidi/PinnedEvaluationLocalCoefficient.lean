import Langlands.Representation.Shahidi.JacquetMultiplicityProof
import Langlands.Representation.Shahidi.PinnedEvaluationAnalyticJacquet
import Langlands.Representation.Shahidi.PinnedEvaluationGamma
import Langlands.Representation.Shahidi.PinnedEvaluationIntertwining
import Langlands.Representation.Shahidi.PinnedEvaluationSphericalIntertwining

/-! # The spherical local coefficient identity -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining RankinSelberg Whittaker

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T₀).topology
private local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
private local instance : IsTopologicalRing F.Carrier := localCoefficientGammaTopologicalRing T₀
private local instance : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩
private local instance (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T₀).generalLinearTopologicalGroup d

local notation "q₀" => PadicField.TopologicalData.residueCardinality T₀
local notation "ϖ₀" => Unramified.uniformizerUnit_isUniformizingElement F

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "source" => PadicField.TopologicalData.ShahidiSourceSpace T₀ hm hn
local notation "target" => PadicField.TopologicalData.ShahidiTargetSpace T₀ hm hn
local notation "eval" => PadicField.TopologicalData.shahidiSourceEval T₀ hm hn
local notation "targetEval" => PadicField.TopologicalData.shahidiTargetEval T₀ hm hn
local notation "ρ" => pairRepresentation hm hn π₁ π₂
local notation "μ" => OpenCell.matrixHaar F (n + 1) (m + 1)
local notation "μ'" => OpenCell.matrixHaar F (m + 1) (n + 1)
local notation "sourceDomain" => PadicField.TopologicalData.shahidiSourceDomain T₀ hm hn
local notation "revSource" => PadicField.TopologicalData.ShahidiSourceSpace T₀ hn hm
local notation "revEval" => PadicField.TopologicalData.shahidiSourceEval T₀ hn hm
local notation "K₀" => maximalCompact T₀ (m + 1 + (n + 1))
local notation "K₀'" => maximalCompact T₀ (n + 1 + (m + 1))
local notation "d₀" => ((m + 1) * (n + 1))

open Conductor.UnramifiedPrincipalSeries

variable {s : ℂ}

set_option maxHeartbeats 1000000 in
/-- The weak-integral convergence domain is full for any pair equivalent
to a pair with full convergence domain, including across carrier universes. -/
theorem shahidiSourceDomain_eq_top_of_equiv
    {W₁ W₂ : Type uW} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {τ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁}
    {τ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂}
    (e₁ : π₁.Equiv τ₁) (e₂ : π₂.Equiv τ₂)
    (hD : sourceDomain s τ₁ τ₂ μ = ⊤) :
    sourceDomain s π₁ π₂ μ = ⊤ := by
  let B := twoBlocks (m + 1) (n + 1) hm hn
  let e (i : Fin 2) : (pairFamily π₁ π₂ i).Equiv (pairFamily τ₁ τ₂ i) :=
    Fin.cases e₁ (Fin.cases e₂ finZeroElim) i
  let eT (i : Fin 2) : ((T₀).shahidiTwistedPair s π₁ π₂ i).Equiv ((T₀).shahidiTwistedPair s τ₁ τ₂ i) :=
    Fin.cases (twistEquiv ((T₀).determinantComplexPower (m + 1) (s / 2)) e₁)
      (Fin.cases (twistEquiv ((T₀).determinantComplexPower (n + 1) (-(s / 2))) e₂) finZeroElim) i
  let S := (T₀).normalizedProductInducedEquiv B eT
  let back := FiniteTensor.externalMap (fun i => (e i).symm.toIntertwiningMap)
  refine eq_top_iff.mpr fun f _ => ?_
  let f' : source s τ₁ τ₂ := S f
  have hf' : f' ∈ sourceDomain s τ₁ τ₂ μ := by rw [hD]; exact Submodule.mem_top
  obtain ⟨A, hA⟩ := mem_intertwiningDomain.mp ((mem_convergenceDomain hm hn τ₁ τ₂ μ f').mp hf')
  have he (x : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
      back (eval s τ₁ τ₂ f' x) = eval s π₁ π₂ f x := by
    have hmap : (fun i => ((e i).symm.toIntertwiningMap).toLinearMap) =
        (fun i => ((eT i).symm.toIntertwiningMap).toLinearMap) := by
      funext i
      fin_cases i <;> rfl
    change PiTensorProduct.map (fun i => ((e i).symm.toIntertwiningMap).toLinearMap)
      (eval s τ₁ τ₂ f' x) = _
    rw [hmap]
    change eval s π₁ π₂ (S.symm (S f)) x = _
    rw [S.symm_apply_apply]
  refine (mem_convergenceDomain hm hn π₁ π₂ μ f).mpr
    (mem_intertwiningDomain.mpr ⟨fun g => back (A g), fun g => ?_⟩)
  have h := (hA g).map back
  change SmoothWeakIntegral.HasIntegral ρ μ (fun a =>
    back (eval s τ₁ τ₂ f' (blockWeyl _ _ F.Carrier * intertwiningUnipotent _ _ F.Carrier a * g)))
    (back (A g)) at h
  simp_rw [he] at h
  exact h

private def totalShahidiIntertwining
    (hμ : IsModulusScaling hm hn (T₀).shahidiAbsoluteValue μ)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hD : sourceDomain s π₁ π₂ μ = ⊤) : source s π₁ π₂ →ₗ[ℂ] target s π₁ π₂ :=
  ((T₀).shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂).comp
    (LinearMap.id.codRestrict _ (fun f => by rw [hD]; exact Submodule.mem_top))

set_option maxHeartbeats 600000 in
private theorem hasIntertwiningIntegral_total
    (hμ : IsModulusScaling hm hn (T₀).shahidiAbsoluteValue μ)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) (hD : sourceDomain s π₁ π₂ μ = ⊤)
    (f : source s π₁ π₂) :
    HasIntertwiningIntegral (m + 1) (n + 1) ρ μ (eval s π₁ π₂ f)
      (fun g => pairFlip.symm (targetEval s π₁ π₂
        (totalShahidiIntertwining F π₁ π₂ hμ hπ₁ hπ₂ hD f) g)) :=
  fun g => (T₀).hasIntegral_shahidiIntertwining hm hn s hμ hπ₁ hπ₂
    ⟨f, by rw [hD]; exact Submodule.mem_top⟩ g

set_option maxHeartbeats 600000 in
private theorem totalShahidiIntertwining_translate
    (hμ : IsModulusScaling hm hn (T₀).shahidiAbsoluteValue μ)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) (hD : sourceDomain s π₁ π₂ μ = ⊤)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) (f : source s π₁ π₂) :
    let A := totalShahidiIntertwining F π₁ π₂ hμ hπ₁ hπ₂ hD
    A ((T₀).shahidiSource hm hn s π₁ π₂ g f) = (T₀).shahidiTarget hm hn s π₁ π₂ g (A f) := by
  let B := twoBlocks (m + 1) (n + 1) hm hn
  let := (T₀).leviTopologicalGroup B
  intro A
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change targetEval s π₁ π₂ (A ((T₀).shahidiSource hm hn s π₁ π₂ g f)) x =
    targetEval s π₁ π₂ ((T₀).shahidiTarget hm hn s π₁ π₂ g (A f)) x
  rw [PadicField.TopologicalData.shahidiTarget_apply]
  apply pairFlip.symm.injective
  have h := hasIntertwiningIntegral_total F π₁ π₂ hμ hπ₁ hπ₂ hD ((T₀).shahidiSource hm hn s π₁ π₂ g f) x
  have h' := hasIntertwiningIntegral_total F π₁ π₂ hμ hπ₁ hπ₂ hD f (x * g)
  have he : intertwiningIntegrand (m + 1) (n + 1) x (eval s π₁ π₂ ((T₀).shahidiSource hm hn s π₁ π₂ g f)) =
      intertwiningIntegrand (m + 1) (n + 1) (x * g) (eval s π₁ π₂ f) := by
    funext a
    simp only [intertwiningIntegrand_apply, PadicField.TopologicalData.shahidiSource_apply, mul_assoc]
  rw [he] at h
  exact h.unique ((T₀).leviCompactOpenCofinal B) (isSmooth_pairRepresentation hm hn hπ₁ hπ₂) h'

private theorem sphericalJacquetNumerator_ne_zero {s : ℂ} (hs : 0 < s.re) :
    1 - spectralPoint q₀ (1 + s) ≠ 0 := by
  have hq : 1 < q₀ := (T₀).residueCardinality_gt_one
  have hqR : (1 : ℝ) < q₀ := by exact_mod_cast hq
  have hsmall : ‖spectralPoint q₀ (1 + s)‖ < 1 := by
    rw [HighlyRamified.norm_spectralPoint (zero_lt_one.trans hq),
      Complex.add_re, Complex.one_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hqR (by linarith)
  exact sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hsmall; exact (lt_irrefl _) hsmall

private theorem localCoefficient_value_identity (s : ℂ) (d : ℕ) :
    let z := spectralPoint q₀ s
    let z' := spectralPoint q₀ (1 - s)
    let N := 1 - spectralPoint q₀ (1 + s)
    (N / (1 - z)) ^ d * (1 - z') ^ d =
      (((1 - z) / (1 - z')) ^ d)⁻¹ * N ^ d := by
  intro z z' N
  rw [← mul_pow, ← inv_pow, ← mul_pow, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm N]

set_option maxHeartbeats 600000 in
/-- Multiplicity one determines the pullback of a target Whittaker functional
from its value on any source section with nonzero Jacquet value. -/
private theorem spherical_value_determines_localCoefficient
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T₀).additiveConductor ψ = 0)
    (hπ₁ : IsGeneric ψ m π₁) (hπ₂ : IsGeneric ψ n π₂)
    (hD : sourceDomain s π₁ π₂ μ = ⊤)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (J : glFunctionals ψ (m + 1 + n) ((T₀).shahidiSource hm hn s π₁ π₂))
    (J' : glFunctionals ψ (m + 1 + n) ((T₀).shahidiTarget hm hn s π₁ π₂))
    (hJ : (T₀).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ J.val)
    (hJ' : (T₀).IsLeviTargetJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ' J'.val)
    (f₀ : source s π₁ π₂) (hf₀ : J.val f₀ ≠ 0)
    (c : ℂ) (hc : c ≠ 0)
    (hvalue : J'.val (totalShahidiIntertwining F π₁ π₂
      ((T₀).isModulusScaling_padic hm hn μ) hπ₁.2.1.1 hπ₂.2.1.1 hD f₀) = c⁻¹ * J.val f₀) :
    IsLeviLocalCoefficientAt m n ψ ρ (pairFunctional ℓ₁ ℓ₂) (pairFunctional ℓ₁ ℓ₂) μ μ μ'
      ((T₀).shahidiSourceFunctions π₁ π₂ s) c := by
  let hμ := (T₀).isModulusScaling_padic hm hn μ
  let A := totalShahidiIntertwining F π₁ π₂ hμ hπ₁.2.1.1 hπ₂.2.1.1 hD
  have hJ₀ : J.val ≠ 0 := by
    intro h
    exact hf₀ (by rw [h, LinearMap.zero_apply])
  have hcomp : J'.val.comp A ∈ glFunctionals ψ (m + 1 + n) ((T₀).shahidiSource hm hn s π₁ π₂) := by
    intro u f
    change J'.val (A ((T₀).shahidiSource hm hn s π₁ π₂ (u : GeneralLinear _ F.Carrier) f)) = _
    rw [totalShahidiIntertwining_translate F π₁ π₂ hμ hπ₁.2.1.1 hπ₂.2.1.1 hD]
    exact J'.property u (A f)
  obtain ⟨a, ha⟩ := ((T₀).shahidiInducedWhittakerMultiplicityOne m n ψ hψ V₁ V₂ π₁ π₂ hπ₁ hπ₂ s).1
    J.val J.property hJ₀ (J'.val.comp A) hcomp
  have he (f : source s π₁ π₂) : J'.val (A f) = a * J.val f :=
    LinearMap.congr_fun ha f
  have ha' : a = c⁻¹ := mul_right_cancel₀ hf₀ ((he f₀).symm.trans hvalue)
  rintro _ ⟨f, rfl⟩
  refine ⟨hc, fun g => pairFlip.symm (targetEval s π₁ π₂ (A f) g),
    J.val f, J'.val (A f), hasIntertwiningIntegral_total F π₁ π₂ hμ hπ₁.2.1.1 hπ₂.2.1.1 hD f,
    hJ f, ?_, by rw [he, ha']⟩
  have h := hJ' (A f)
  unfold HasLeviSwappedJacquetIntegral at h ⊢
  rw [swappedJacquetIntegrand_pairFlip_symm]
  exact h

set_option maxHeartbeats 1500000 in
/-- The two spherical Jacquet values and the spherical block-swap scalar
give the stabilized local coefficient on the entire source. -/
theorem pinnedLocalCoefficientFor_of_spherical
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T₀).additiveConductor ψ = 0)
    (hπ₁ : IsGeneric ψ m π₁) (hπ₂ : IsGeneric ψ n π₂)
    (σ : ℝ) (hD : ∀ s : ℂ, σ < s.re → sourceDomain s π₁ π₂ μ = ⊤)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (e₁ : V₁ →ₗ[ℂ] ℂ) (e₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)
    (he₁ : ∀ w, (∀ k ∈ maximalCompact T₀ (m + 1), π₁ k w = w) → w = e₁ w • v₁)
    (he₂ : ∀ w, (∀ k ∈ maximalCompact T₀ (n + 1), π₂ k w = w) → w = e₂ w • v₂)
    (ht₁ : ∀ g, e₁ (π₁ g v₁) =
      value ϖ₀ m (sphericalSection ϖ₀ m (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (fun _ => 1)) g)
    (ht₂ : ∀ g, e₂ (π₂ g v₂) =
      value ϖ₀ n (sphericalSection ϖ₀ n (show IsResidueCardinality (F := F.Carrier) q₀ from rfl)
        (fun _ => 1)) g)
    (f : ∀ s : ℂ, source s π₁ π₂) (f' : ∀ s : ℂ, revSource s π₂ π₁)
    (hf₁ : ∀ s, eval s π₁ π₂ (f s) 1 = pairTensor v₁ v₂)
    (hf₁' : ∀ s, revEval s π₂ π₁ (f' s) 1 = pairTensor v₂ v₁)
    (hf : ∀ s g k, k ∈ K₀ → eval s π₁ π₂ (f s) (g * k) = eval s π₁ π₂ (f s) g)
    (hf' : ∀ s g k, k ∈ K₀' → revEval s π₂ π₁ (f' s) (g * k) = revEval s π₂ π₁ (f' s) g)
    (J : ∀ s, glFunctionals ψ (m + 1 + n) ((T₀).shahidiSource hm hn s π₁ π₂))
    (J' : ∀ s, glFunctionals ψ (m + 1 + n) ((T₀).shahidiTarget hm hn s π₁ π₂))
    (Jrev : ∀ s, revSource s π₂ π₁ →ₗ[ℂ] ℂ)
    (hJ : ∀ s, (T₀).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ (J s).val)
    (hJ' : ∀ s, (T₀).IsLeviTargetJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ' (J' s).val)
    (hJrev : ∀ s t, (J' s).val t = Jrev (-s)
      ((T₀).normalizedProductInducedRankCastEquiv (twoBlocks (n + 1) (m + 1) hn hm)
        (Nat.add_comm (n + 1) (m + 1)) (V := pairCarrier V₂ V₁) ((T₀).shahidiTwistedPair (-s) π₂ π₁) t))
    (hvalue : ∀ s, (J s).val (f s) = (1 - spectralPoint q₀ (1 + s)) ^ d₀)
    (hvalue' : ∀ s, Jrev s (f' s) = (1 - spectralPoint q₀ (1 + s)) ^ d₀) :
    (T₀).IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μ μ' ℓ₁ ℓ₂
      (trivialUnramifiedPairGamma F m n) := by
  refine ⟨max σ 1, fun s hs => ?_⟩
  have hs₁ : 1 < s.re := (le_max_right σ 1).trans_lt hs
  have hs₀ : 0 < s.re := zero_lt_one.trans hs₁
  obtain ⟨hd, hc, hc₀⟩ := trivialUnramifiedPairGamma_at_spectralPoint F m n hs₁
  have hnonzero : (J s).val (f s) ≠ 0 := by
    rw [hvalue]
    exact pow_ne_zero _ (sphericalJacquetNumerator_ne_zero F hs₀)
  refine ⟨hd, ⟨eval s π₁ π₂ (f s), ⟨f s, rfl⟩, (J s).val (f s), hJ s (f s), hnonzero⟩, ?_⟩
  have hDₛ := hD s ((le_max_left σ 1).trans_lt hs)
  apply spherical_value_determines_localCoefficient F π₁ π₂ ψ hψ hπ₁ hπ₂ hDₛ ℓ₁ ℓ₂
    (J s) (J' s) (hJ s) (hJ' s) (f s) hnonzero _ hc₀
  let hμ := (T₀).isModulusScaling_padic hm hn μ
  let fₛ : sourceDomain s π₁ π₂ μ := ⟨f s, by rw [hDₛ]; exact Submodule.mem_top⟩
  let t := (T₀).shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁.2.1.1 hπ₂.2.1.1 fₛ
  change (J' s).val t = _
  have hts := shahidiIntertwining_rightSpherical F π₁ π₂ hμ hπ₁.2.1.1 hπ₂.2.1.1 fₛ (hf s)
  have ht := sphericalShahidiTarget_reindex_eq_smul F π₁ π₂ t (f' (-s)) v₁ v₂ e₁ e₂
    he₁ he₂ hts (hf' (-s)) (hf₁' (-s))
  have hK := sphericalShahidiIntertwining_scalar F π₁ π₂ hs₀ hμ hπ₁.2.1.1 hπ₂.2.1.1
    fₛ v₁ v₂ e₁ e₂ (hf₁ s) (hf s) ht₁ ht₂
  rw [pairFunctional_pairFlip_symm] at hK
  rw [hJrev, ht, map_smul, hvalue', hvalue, hc]
  change (pairFunctional e₂ e₁ (targetEval s π₁ π₂ t 1)) *
    (1 - spectralPoint q₀ (1 + -s)) ^ d₀ = _
  rw [show (1 : ℂ) + -s = 1 - s from (sub_eq_add_neg _ _).symm, show
    pairFunctional e₂ e₁ (targetEval s π₁ π₂ t 1) = _ from hK]
  exact localCoefficient_value_identity F s d₀

end Langlands.Shahidi
