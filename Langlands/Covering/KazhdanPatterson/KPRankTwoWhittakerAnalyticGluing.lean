import Langlands.Covering.KazhdanPatterson.KPComplexRootCharacterExponent
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerTranslation
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerCorollaryLine
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerLineGluing
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerNormalization

/-! # The residue of a finite Whittaker expression from Corollary II.2.4 -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Set Langlands.Global Langlands.GeneralLinear
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open Langlands.LocalFactor.Archimedean
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology Manifold

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K 2 →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
  (ε : A →* ℂˣ) (j : KPComplexPlaceLiftFamily D)

local notation "Parameters" => (Fin 2 → ℂ)
local notation "Place" => NumberField.InfinitePlace K
local notation "Functions" => (Langlands.GeneralLinear 2 ℂ → ℂ)
local notation "E" => D.cocycle.Extension
local notation "Coordinates" => (InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) → ℂ)

set_option maxHeartbeats 2500000 in
/-- A product formula relating a finite expression to a single Eisenstein family
at finite translates gives meromorphic continuations for all translates and a
common scalar relating their residues to the exceptional Whittaker coefficient. -/
theorem exists_kpRankTwoWhittakerContinuation_of_product
    (hCor : KPFiniteWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε j)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hωex : IsKPAdelicExceptionalCharacter D c ω)
    (χ : Fin 2 → Fin 2 → HeckeCharacter K)
    (hχ : ∀ i j : Fin 2, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (Λ : Fin 2 → Fin 2 → ℂ → ℂ)
    (hΛ : ∀ i j : Fin 2, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : Parameters → (E → ℂ) → E → ℂ) (U : Set Parameters)
    (hEis : ∀ ν ∈ kpEisensteinConvergenceSet l,
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ F : Parameters → E → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν))
    (hEismer : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : E,
      IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => Eis ν f g) U)
    (θ : (E → ℂ) → E → ℂ)
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    (hθinv : letI := D.adelicTopology
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        θ f ∈ continuousRationalInvariantFunctions σ)
    (hθright : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ (h : E),
      θ (fun x => f (x * h)) = fun x => θ f (x * h))
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ₀ : ∃ x, ψ x ≠ 1)
    (hψarch : ∀ (v : Place) (x : Langlands.Global.InfiniteCompletion K v),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
        complexStandardCharacter
          (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (IsTotallyComplex.isComplex v) x))
    (k : Place → Fin 2 → ℤ) (s : Place → Parameters)
    (hχarch : ∀ i j : Fin 2, i < j →
      ∀ (v : Place) (z : (Langlands.Global.InfiniteCompletion K v)ˣ),
        ((χ i j).infiniteComponent v z : ℂ) =
          kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
            (kpComplexPlaceUnit v z))
    (J : Place → Parameters → Functions →ₗ[ℂ] ℂ)
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v))
    (δ : Place → Fin 2 → ℝ) (φ : Place → Coordinates → ℝ)
    (hδ : ∀ v i, 0 < δ v i) (hφ : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (φ v))
    {H : Type*} (x : H → kpFiniteAdelicCover D) (localSum : ℂ → H → ℂ)
    (archWeight : ℂ → ℂ) (hWeight : Differentiable ℂ archWeight) (hWeight₀ : archWeight 0 ≠ 0)
    {b₁ : ℝ} (hWeightRight : ∀ z, b₁ < z.re → archWeight z ≠ 0) :
    letI := D.adelicTopology
    let sections := kpEisensteinSections D c σ hOpen hπ hA hσ ω
    let W := borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
    let archF v := KPComplexOpenCell.openCellSection (k v) (δ v) (φ v)
    let archJ v t := kpComplexCoordinateJacquetIntegral (archF v t)
    (∀ v, Differentiable ℂ (archJ v)) → (∀ v, archJ v (s v) ≠ 0) →
    ∀ (f : E → ℂ), f ∈ sections →
    ∀ G : kpFiniteAdelicCover D → ℂ,
      IsKPComplexSectionFactorization D j f G (fun v => archF v (s v)) →
      (∀ F : Place → Parameters → Functions, (∀ v, IsKPComplexFlatFamily (k v) (F v)) →
        ∃ g ∈ sections, IsKPComplexSectionFactorization D j g G (fun v => F v (s v))) →
      (∀ z, b₁ < z.re → ∀ h,
        archWeight z * kpRankTwoJacquetLineProduct s archJ z * localSum z h =
          W (kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) f
            (z • kpRankTwoRootDirection))) (x h)) →
      ∃ (Φ : ℂ → H → ℂ) (b : ℝ) (C : ℂ), C ≠ 0 ∧
        (∀ h, Meromorphic (fun z => Φ z h)) ∧
        (∀ z, b < z.re → ∀ h, Φ z h = kpRankTwoWhittakerEulerFactor K n z * localSum z h) ∧
        ∀ h, Tendsto (fun z => (z / 2) * Φ z h) (𝓝[≠] 0) (𝓝 (C * W (θ f) (x h))) := by
  classical
  intro sections W archF archJ hJent hJ₀ f hf G hfG hG hBridge
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let ν (z : ℂ) := z • kpRankTwoRootDirection
  let L := kpRankTwoWhittakerEulerFactor K n
  let P := kpRankTwoJacquetLineProduct s archJ
  let Q := kpRankTwoWhittakerLineNormalization n k s
  let R (z : ℂ) := (Real.pi : ℂ) ^ Fintype.card Place * Λ 0 1 (1 + (n : ℂ) * z)
  let archCorrection := kpRankTwoWhittakerArchimedeanCorrection K n
  let B (z : ℂ) := (kpFiniteRootLFunction n k s 0 1 (Λ 0 1) ((n : ℂ) * z))⁻¹ * P 0
  have h01 : (0 : Fin 2) < 1 := by decide
  have hroot := hωex.rootCharacter_eq (i := 0) (j := 1) (by decide) (hχ 0 1 h01)
  have hχnorm : χ 0 1 = HeckeCharacter.normPower K 1 := by
    apply HeckeCharacter.ext_onIdeles
    intro x'
    rw [HeckeCharacter.normPower_onIdeles, Complex.cpow_one]
    exact hroot x'
  have hΛnorm := hΛ 0 1 h01
  rw [hχnorm] at hΛnorm
  have harch (v : Place) := hωex.eq_of_infiniteComponent
    (i := 0) (j := 1) (by decide) (hχ 0 1 h01) (hχarch 0 1 h01 v)
  have hk (v : Place) : k v 0 = k v 1 := by
    have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (harch v).1).resolve_left hn)
  have hs (v : Place) : (n : ℂ) * (s v 0 - s v 1) = 1 := (harch v).2
  obtain ⟨bL, hbL, hLc, hLeq⟩ := exists_kpRankTwoWhittakerEulerFactor_eq (n := n) hΛnorm
  let b₀ := max (max bL b₁) (1 - l 0 + l 1)
  let b := b₀ + 1
  have hb₀ : 0 < b₀ := hbL.trans_le ((le_max_left bL b₁).trans (le_max_left _ _))
  have hL₀ : bL ≤ b₀ := (le_max_left bL b₁).trans (le_max_left _ _)
  have hB₁ : b₁ ≤ b₀ := (le_max_right bL b₁).trans (le_max_left _ _)
  have hbE : 1 - l 0 + l 1 ≤ b₀ := le_max_right _ _
  have hbS (v : Place) : -(s v 0 - s v 1).re ≤ b₀ := by
    have hh := congrArg Complex.re (hs v)
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.one_re] at hh
    exact (neg_nonpos.mpr (pos_of_mul_pos_right (hh ▸ zero_lt_one) (Nat.cast_nonneg n)).le).trans hb₀.le
  have hν {z : ℂ} (hz : b₀ < z.re) : ν z ∈ kpEisensteinConvergenceSet l :=
    mem_kpEisensteinConvergenceSet_of_kpRankTwoRootDifference
      (by simpa only [ν, kpRankTwoRootDifference_smul_direction] using hbE.trans_lt hz)
  have hPd : Differentiable ℂ P := differentiable_kpRankTwoJacquetLineProduct hJent
  have hP₀ : P 0 ≠ 0 := by
    simp only [P, kpRankTwoJacquetLineProduct, zero_smul, add_zero]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => hJ₀ w
  have ⟨hB₀, C, hC₀, hReg⟩ := exists_kpRankTwoWhittaker_scalarLimit hΛnorm k s hk hs
    hWeight.continuous.continuousAt hWeight₀ hP₀
  obtain ⟨a, ha, hCorG⟩ := hCor.exists_rankTwo_line D c hOpen hπ hA σ hσ ε j hω hl hωex χ hχ Λ hΛ
    Eis U hEis hEismer θ hθ ψ hψ hψK hψ₀ hψarch k s hχarch J hJ δ φ hδ hφ hbE hbS hJent hJ₀
  have hlin := IsKPExceptionalResidue.map_add_smul D c hOpen hπ hA σ hσ ω
    hω hl hEis hEismer (fun i j hij => (hΛ i j hij).1) hθ
  let θlin : sections →ₗ[ℂ] E → ℂ :=
    { toFun := fun g => θ g
      map_add' := fun g g' => hlin.1 g g.property g' g'.property
      map_smul' := fun a g => hlin.2 a g g.property }
  have hθtrans (h : kpFiniteAdelicCover D) (g : sections)
      (hg : ∀ y, (g : E → ℂ) y = f (y * h)) :
      θlin g = fun y => θlin ⟨f, hf⟩ (y * h) := by
    change θ g = fun y => θ f (y * h)
    rw [funext hg, hθright f hf]
  have hnd (h : H) :
      ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ z, b < z.re → M z = L z * localSum z h) ∧
        Tendsto (fun z => (z / 2) * M z) (𝓝[≠] 0) (𝓝 ((C * (a : ℂ)) * W (θ f) (x h))) := by
    obtain ⟨T, coeff, fs, Gs, ha', hf', hG', hsum, hsumθ⟩ :=
      exists_kpFiniteWhittakerRightTranslation D c hOpen hπ hA σ hσ j hω hl
        hf hfG hG ψ hψ hψK θlin (fun g => hθinv g g.property) (x h) (hθtrans (x h))
    let cLine (t : Fin 2 → ℝ) (z : ℂ) := coeff t (ν z)
    have hc (t : Fin 2 → ℝ) : Differentiable ℂ (cLine t) :=
      (ha' t).1.comp (differentiable_id.smul_const kpRankTwoRootDirection)
    have hc₀ (t : Fin 2 → ℝ) : cLine t 0 = 1 := by
      simpa only [cLine, ν, zero_smul] using (ha' t).2
    choose V M hVo hVd hMm hFact hMlim using fun t => hCorG (Gs t) (hG' t) (fs t)
      (fs t).property (hf' t)
    let Wline (t : Fin 2 → ℝ) (z : ℂ) := W (kpEisensteinSeries D σ (flatBorelFamily p (fs t) (ν z))) 1
    have hWin : ContinuousOn (fun z => W (kpEisensteinSeries D σ (flatBorelFamily p f (ν z))) (x h))
        {z | b₀ < z.re} :=
      (differentiableOn_borelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily
        D c hOpen hπ hA σ hσ hω hl hf ψ hψ hψK (x h)).continuousOn.comp
        (by fun_prop) (fun _ hz => hν hz)
    have hSC : ContinuousOn (fun z => L z * localSum z h) {z | b₀ < z.re ∧ P z ≠ 0} := by
      have hden : ContinuousOn (fun z => archWeight z * P z) {z | b₀ < z.re ∧ P z ≠ 0} :=
        hWeight.continuous.continuousOn.mul hPd.continuous.continuousOn
      have hnz (z : ℂ) (hz : z ∈ {z | b₀ < z.re ∧ P z ≠ 0}) :
          archWeight z * P z ≠ 0 := mul_ne_zero (hWeightRight z (hB₁.trans_lt hz.1)) hz.2
      have hS := (hWin.mono (fun _ hz => hz.1)).div hden hnz
      refine ((hLc.mono (fun _ hz => hL₀.trans_lt hz.1)).mul hS).congr fun z hz => ?_
      simp only [Pi.mul_apply, Pi.div_apply]
      rw [← hBridge z (hB₁.trans_lt hz.1) h, mul_div_cancel_left₀ _ (hnz z hz)]
    obtain ⟨M', hM', hM'eq, hM'lim⟩ :=
      exists_kpRankTwoWhittakerContinuation_of_line T (b₀ := b₀) (b := b) (lt_add_of_pos_right _ zero_lt_one)
        (hb₀.trans (lt_add_of_pos_right _ zero_lt_one)) (A := archWeight) (P := P) (Q := Q)
        (R := R) (G := archCorrection) (L := L) (S := fun z => localSum z h) (B := B) (F := M)
        (W := Wline) (c := cLine) (V := V) (ρ := fun t => (a : ℂ) * W (θ (fs t)) 1)
        (fun z => (hWeight.analyticAt z).meromorphicAt) (meromorphic_kpRankTwoWhittakerLineNormalization n k s)
        (fun z => ((differentiable_kpRankTwoWhittakerArchimedeanCorrection K n).analyticAt z).meromorphicAt)
        (fun z hz => hWeightRight z (hB₁.trans_lt hz))
        (fun z _ => hPd.analyticAt z) (exists_kpRankTwoJacquetLineProduct_ne_zero hJent hJ₀ b₀)
        (fun z hz => hLeq z (hL₀.trans_lt hz)) hSC (fun t _ => hMm t)
        (fun t _ z => ((hc t).analyticAt z).meromorphicAt) (fun t _ => (hc t).continuous.continuousAt)
        (fun t _ => ⟨hVo t, hVd t⟩) (fun t _ ν' hν' hz => by
          have he := hFact t ν' hν' hz
          rw [kpRankTwoArchimedeanWhittakerLineProduct_eq_mul] at he
          exact he)
        (fun z hz => (hBridge z (hB₁.trans_lt hz) h).trans (hsum (ν z) (hν hz)))
        hB₀ (fun t _ => hMlim t) hReg
    · refine ⟨M', hM', hM'eq, ?_⟩
      simp_rw [hc₀, one_mul] at hM'lim
      change W (θ f) (x h) = ∑ t ∈ T, W (θ (fs t)) 1 at hsumθ
      rwa [← Finset.mul_sum, ← hsumθ, ← mul_assoc] at hM'lim
  choose Φ hΦ hΦeq hΦlim using hnd
  exact ⟨fun z h => Φ h z, b, C * (a : ℂ), mul_ne_zero hC₀ (by exact_mod_cast ha.ne'), hΦ,
    fun z hz h => hΦeq h z hz, hΦlim⟩

end Langlands.KazhdanPatterson
