import Langlands.Global.Factors.CuspidalPairEisensteinPadicFiber
import Langlands.Representation.Shahidi.IntertwiningPadicFiniteEvaluation
import Langlands.Representation.Shahidi.IntertwiningStatements
import Langlands.Representation.Shahidi.OpenCellHaar

/-! # The finite-place block-swap integral as a Shahidi intertwining integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein.Oneplace

open Automorphic FiniteAdelicGL GeneralLinearResidual HarmonicAnalysis MeasureTheory NumberField
  Shahidi SmoothWeakIntegral
open scoped BigOperators ENNReal NNReal

universe u w

section Convergence

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
variable {V W : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (π : Representation ℂ (GeneralLinear m K.Carrier) V)
  (τ : Representation ℂ (GeneralLinear n K.Carrier) W)

local notation "Mat" => Matrix (Fin n) (Fin m) K.Carrier

set_option maxHeartbeats 1000000 in
/-- The convergence half-plane for the product Haar measure is valid for any additive
Haar measure on the open-cell matrix coordinates. -/
private theorem shahidi_convergence_addHaar
    (hconv : K.canonicalTopologicalData.ShahidiIntertwiningConvergenceStatement.{u, w} hm hn) :
    let L := K.canonicalTopologicalData
    letI := L.topology
    letI := L.valuativeRel
    letI := L.localField
    letI := L.secondCountableTopology
    ∀ [MeasurableSpace K.Carrier] [BorelSpace K.Carrier],
      IsAdmissible π → IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear m K.Carrier)) π.asModule →
      IsAdmissible τ → IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear n K.Carrier)) τ.asModule →
      ∃ a : ℝ, ∀ (μ : Measure Mat) [μ.IsAddHaarMeasure] (s : ℂ), a < s.re →
        L.shahidiSourceDomain hm hn s π τ μ = ⊤ := by
  intro L
  let := L.topology
  let := L.valuativeRel
  let := L.localField
  let := L.secondCountableTopology
  intro mK hB hπ hπsimple hτ hτsimple
  have hBorel : mK = borel K.Carrier := hB.measurable_eq
  subst mK
  let := borel K.Carrier
  let μ₀ := OpenCell.matrixHaar K n m
  obtain ⟨a, ha⟩ := hconv (OpenCell.haarK K) V W π τ hπ hπsimple hτ hτsimple
  refine ⟨a, fun μ _ s hs => eq_top_iff.mpr (fun f _ => ?_)⟩
  let : LocallyCompactSpace Mat :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin m → K.Carrier))
  let : μ₀.IsAddHaarMeasure := OpenCell.matrixHaar_isAddHaar K n m
  let c := Measure.addHaarScalarFactor μ μ₀
  have hμ : μ = c • μ₀ := Measure.isAddLeftInvariant_eq_smul μ μ₀
  have hf : f ∈ L.shahidiSourceDomain hm hn s π τ μ₀ :=
    (ha s hs).symm ▸ Submodule.mem_top
  obtain ⟨A, hA⟩ := mem_intertwiningDomain.mp ((mem_convergenceDomain hm hn π τ μ₀ f).mp hf)
  apply (mem_convergenceDomain hm hn π τ μ f).mpr
  refine mem_intertwiningDomain.mpr ⟨fun g => ((c : ℝ) : ℂ) • A g, fun g ℓ => ?_⟩
  rw [hμ]
  obtain ⟨hi, he⟩ := hA g ℓ
  refine ⟨hi.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, he, map_smul]
  rfl

end Convergence

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "m" => (r + 1)
local notation "n" => (t + 1)
local notation "N" => (r + t + 2)
local notation "Mat" => Matrix (Fin n) (Fin m) (Adeles F)
local notation "Rect" v:max => Matrix (Fin n) (Fin m) (FiniteCompletion F v)
local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t

private abbrev padicData (v : FinitePlace F) :=
  (CompletionPadic.padicField v).canonicalTopologicalData

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

private theorem padicBlockSwapModulusScaling (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] : IsModulusScaling hm hn (padicData v).shahidiAbsoluteValue μ := by
  let L := padicData v
  let := L.topology
  let := L.valuativeRel
  let := L.localField
  let := L.secondCountableTopology
  let := padicBlockSwapCanonicalBorel v
  let := padicBlockSwapCanonicalHaar v μ
  exact L.isModulusScaling_padic hm hn μ

private theorem padicSmooth (v : FinitePlace F) {k : ℕ}
    (P : SmoothRep.{0, u, w} ℂ (FiniteLocalGL F k v)) :
    @IsSmooth ℂ (FiniteLocalGL F k v) P _ _ _ _
      ((padicData v).generalLinearTopology k) P.representation :=
  (congrArg (fun T => @IsSmooth ℂ (FiniteLocalGL F k v) P _ _ _ _ T P.representation)
    (localGL_topology_eq F v k)).mp P.isSmooth

private theorem padicAdmissible (v : FinitePlace F) {k : ℕ}
    (P : SmoothRep.{0, u, w} ℂ (FiniteLocalGL F k v)) (hP : P.IsAdmissible) :
    @IsAdmissible ℂ (FiniteLocalGL F k v) P _ _ _ _
      ((padicData v).generalLinearTopology k) P.representation :=
  (congrArg (fun T => @IsAdmissible ℂ (FiniteLocalGL F k v) P _ _ _ _ T P.representation)
    (localGL_topology_eq F v k)).mp hP

private theorem blockSwapScalar_integral (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] (G b : Rect v → ℂ) (c : ℂˣ)
    (hG : Integrable G (localBlockSwapMeasure r t v))
    (hb : ∀ x, G x = (c : ℂ) * b x) :
    Integrable b μ ∧
      (∫ x, G x ∂(localBlockSwapMeasure r t v)) =
        ((c : ℂ) * ((padicBlockSwapMeasureRatio v μ : ℝ) : ℂ)) * (∫ x, b x ∂μ) := by
  let d := padicBlockSwapMeasureRatio v μ
  have hd : (d : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt (padicBlockSwapMeasureRatio_pos v μ))
  have hμ : localBlockSwapMeasure r t v = d • μ := localBlockSwapMeasure_eq_smul v μ
  have hScaled : Integrable (fun x => (c : ℂ) * b x) (d • μ) :=
    hμ ▸ hG.congr (ae_of_all _ hb)
  have hInt : Integrable b μ := (integrable_const_mul_iff c.isUnit b).mp
    ((integrable_smul_measure hd ENNReal.coe_ne_top).mp hScaled)
  refine ⟨hInt, (integral_congr_ae (ae_of_all _ hb)).trans ?_⟩
  rw [hμ, integral_smul_nnreal_measure, integral_const_mul]
  change ((d : ℝ) : ℂ) * ((c : ℂ) * (∫ x, b x ∂μ)) =
    ((c : ℂ) * ((d : ℝ) : ℂ)) * (∫ x, b x ∂μ)
  ring

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
variable (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (v : FinitePlace F)

local notation "π₁" => SmoothRep.representation (D.localFactor v)
local notation "π₂" => SmoothRep.representation (Dd.localFactor v)
local notation "Pair" => PiTensorProduct ℂ (pairCarrier (D.localFactor v) (Dd.localFactor v))

set_option maxHeartbeats 1000000 in
/-- On a right half-plane, the same finite family gives the pointwise expansion with the
away component fixed and the one-place integral in terms of Shahidi's operator. -/
def PadicBlockSwapIntertwiningStatement (μ : Measure (Rect v)) [μ.IsAddHaarMeasure]
    (φ : AdelicGL F N → ℂ) : Prop :=
  let L := padicData v
  let hμ := padicBlockSwapModulusScaling v μ
  let hπ₁ := padicSmooth v (D.localFactor v)
  let hπ₂ := padicSmooth v (Dd.localFactor v)
  ∃ a : ℝ, ∀ (s : ℂ), a < s.re → ∀ (g : AdelicGL F N) (Z : Mat),
    Integrable (blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z)
      (localBlockSwapMeasure r t v) →
    ∃ (d : ℕ) (f : Fin d → L.shahidiSourceDomain hm hn s π₁ π₂ μ)
      (Λ : Fin d → Module.Dual ℂ (Pair)),
      (∀ y, twisted φ s (blockAt F r t v y * padicBlockSwapAway v Z g) =
        (determinantTwist (r := r) (t := t) v s y : ℂ) *
          ∑ i, Λ i (L.shahidiSourceEval hm hn s π₁ π₂ (f i).val y)) ∧
      (∫ x, blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z x
        ∂(localBlockSwapMeasure r t v)) =
        ((determinantTwist (r := r) (t := t) v s (padicBlockSwapPoint v Z g) : ℂ) *
          ((padicBlockSwapMeasureRatio v μ : ℝ) : ℂ)) *
          ∑ i, Λ i (pairFlip.symm (L.shahidiTargetEval hm hn s π₁ π₂
            (L.shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂ (f i))
            (padicBlockSwapPoint v Z g)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem padicBlockSwapIntertwining {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hconv : (padicData v).ShahidiIntertwiningConvergenceStatement.{u, w} hm hn)
    (hπ₁ : (D.localFactor v).IsAdmissible)
    (hπ₁simple : IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F m v)) (π₁).asModule)
    (hπ₂ : (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F n v)) (π₂).asModule)
    (μ : Measure (Rect v)) [μ.IsAddHaarMeasure] :
    PadicBlockSwapIntertwiningStatement D Dd v μ φ := by
  let K := CompletionPadic.padicField v
  let L := padicData v
  let π := π₁
  let τ := π₂
  have hπ := padicAdmissible v (D.localFactor v) hπ₁
  have hτ := padicAdmissible v (Dd.localFactor v) hπ₂
  have hHalf : ∃ a : ℝ, ∀ s : ℂ, a < s.re →
      L.shahidiSourceDomain hm hn s π τ μ = ⊤ := by
    let := L.topology
    let := L.valuativeRel
    let := L.localField
    let := L.secondCountableTopology
    let := padicBlockSwapCanonicalBorel v
    let := padicBlockSwapCanonicalHaar v μ
    obtain ⟨a, ha⟩ := shahidi_convergence_addHaar K hm hn π τ hconv
      hπ hπ₁simple hτ hπ₂simple
    exact ⟨a, ha μ⟩
  obtain ⟨a, ha⟩ := hHalf
  refine ⟨a, fun s hs g Z hInt => ?_⟩
  let h := padicBlockSwapAway v Z g
  let y := padicBlockSwapPoint v Z g
  obtain ⟨d, f, Λ, hf⟩ := exists_padic_local_sections D Dd v hφ hspan s h
    (comp_padicBlockSwapAway v Z g)
  let f' (i : Fin d) : L.shahidiSourceDomain hm hn s π τ μ :=
    ⟨f i, (ha s hs).symm ▸ Submodule.mem_top⟩
  refine ⟨d, f', Λ, hf, ?_⟩
  let c := determinantTwist (r := r) (t := t) v s y
  let b (x : Rect v) := ∑ i, Λ i (L.shahidiSourceEval hm hn s π τ (f i)
    (blockWeyl m n K.Carrier * intertwiningUnipotent m n K.Carrier x * y))
  have hb (x : Rect v) :
      blockSwapLocalFiber v (blockSwapTwistedKernel φ s g) Z x = (c : ℂ) * b x :=
    (blockSwapLocalFiber_eq_twisted_blockAt v Z g φ s x).trans
      ((hf _).trans (congrArg (fun z : ℂˣ => (z : ℂ) * b x)
        (determinantTwist_blockSwap v s x y)))
  obtain ⟨hbInt, hIntegral⟩ := blockSwapScalar_integral v μ _ b c hInt hb
  refine hIntegral.trans (congrArg (fun z : ℂ =>
    ((c : ℂ) * ((padicBlockSwapMeasureRatio v μ : ℝ) : ℂ)) * z) ?_)
  let hμ := padicBlockSwapModulusScaling v μ
  let hπ := padicSmooth v (D.localFactor v)
  let hτ := padicSmooth v (Dd.localFactor v)
  let := L.topology
  let := L.valuativeRel
  let := L.localField
  let := L.secondCountableTopology
  let := padicBlockSwapCanonicalBorel v
  let := padicBlockSwapCanonicalHaar v μ
  have hEval := L.shahidiIntertwining_eval_finset hm hn s (π := π) τ
    (μ := μ) hμ hπ hτ d f' y Λ hbInt
  change (∫ x, b x ∂μ) =
    ∑ i, Λ i (pairFlip.symm (L.shahidiTargetEval hm hn s π τ
      (L.shahidiIntertwining hm hn s π τ hμ hπ hτ (f' i)) y))
  exact hEval

end Langlands.Global.CuspidalPairEisenstein.Oneplace
