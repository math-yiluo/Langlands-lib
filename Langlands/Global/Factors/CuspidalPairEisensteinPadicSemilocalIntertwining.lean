import Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection
import Langlands.Global.Factors.CuspidalPairEisensteinPadicIntertwining
import Langlands.Global.GeneralLinearResidualBlockSwapSemilocalIntegral
import Langlands.Analysis.MultilinearFiniteEvaluation
import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellFiniteTranslation

/-! # The semilocal block-swap integral as Shahidi intertwining integrals at finitely many places

For a cuspidal-pair section `φ` and a finite set `S` of finite places, the semilocal block-swap
integral `blockSwapSemilocalIntegral r t S φ s g Z` is, on a right half-plane, the product over
the places of `S` of the determinant characters and the measure ratios, times a finite sum of
multilinear functionals evaluated at the values at `padicBlockSwapPoint v Z g` of Shahidi's
intertwining operators applied to local source sections. The same local sections give the
pointwise expansion of the section at the semilocal base point
(`padicSemilocalBlockSwapIntertwining`). -/

noncomputable section

open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.CuspidalPairEisenstein.Semilocal

open Automorphic FiniteAdelicGL GeneralLinearResidual HarmonicAnalysis MeasureTheory NumberField
  Shahidi SmoothWeakIntegral Oneplace OpenCellExhaustion FiniteTranslation
  Langlands.Analysis.MultilinearFiniteEvaluation
open scoped BigOperators ENNReal NNReal

universe u w

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

section Geometry

variable (S : Finset (FinitePlace F))

/-- The base point `w u'(Z) g` of the block-swap cell, with its components at the places of `S`
replaced by the identity. -/
def padicBlockSwapSemilocalAway (Z : Mat) (g : AdelicGL F N) : AdelicGL F N :=
  let b := openCellWeyl F r t * openCellUnipotent F r t Z * g
  b * semilocalAt F N S fun v => (comp F N v.1 b)⁻¹

theorem comp_padicBlockSwapSemilocalAway (Z : Mat) (g : AdelicGL F N) {v : FinitePlace F}
    (hv : v ∈ S) : comp F N v (padicBlockSwapSemilocalAway S Z g) = 1 := by
  let b := openCellWeyl F r t * openCellUnipotent F r t Z * g
  have h : comp F N v (semilocalAt F N S fun v => (comp F N v.1 b)⁻¹) = (comp F N v b)⁻¹ :=
    comp_semilocalAt N S (fun v => (comp F N v.1 b)⁻¹) ⟨v, hv⟩
  change comp F N v (b * semilocalAt F N S fun v => (comp F N v.1 b)⁻¹) = 1
  rw [map_mul, h, mul_inv_cancel]

/-- The archimedean component of the sum of local matrices at finitely many finite places is
zero. -/
theorem localMatricesHom_fst (X : ∀ v : S, Rect v.1) (i : Fin (t + 1)) (j : Fin (r + 1)) :
    (localMatricesHom r t S X i j).1 = 0 := by
  change ((∑ v : S, localMatrix v.1 (X v)) i j).1 = 0
  rw [Matrix.sum_apply, Prod.fst_sum]
  exact Finset.sum_eq_zero fun v _ => rfl

set_option maxHeartbeats 600000 in
/-- The block-swap kernel at `Σ_{v ∈ S} localMatrix v (X v) + Z` is the twisted section at the
semilocal matrix with components `w u'(X v) y_v`, `y_v = padicBlockSwapPoint v Z g`, times the
semilocal base point. -/
theorem blockSwapTwistedKernel_localMatricesHom (Z : Mat) (g : AdelicGL F N)
    (φ : AdelicGL F N → ℂ) (s : ℂ) (X : ∀ v : S, Rect v.1) :
    blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z) =
      twisted φ s (blockSemilocal r t S (fun v =>
          blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
            intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) *
            padicBlockSwapPoint v.1 Z g) *
        padicBlockSwapSemilocalAway S Z g) := by
  apply congrArg (twisted φ s)
  rw [openCellUnipotent_add]
  apply adelic_ext
  · have h0 : AdelicGL.infinite F N (openCellUnipotent F r t (localMatricesHom r t S X)) = 1 :=
      infinite_openCellUnipotent (localMatricesHom_fst S X)
    simp only [map_mul, padicBlockSwapSemilocalAway, infinite_semilocalAt, h0, one_mul, mul_one]
  · intro w
    by_cases hw : w ∈ S
    · have hB : comp F N w (blockSemilocal r t S (fun v =>
            blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
              intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) *
              padicBlockSwapPoint v.1 Z g)) =
          GeneralLinear.reindex (blockEquiv r t)
            (blockWeyl (r + 1) (t + 1) (FiniteCompletion F w) *
              intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F w) (X ⟨w, hw⟩) *
              padicBlockSwapPoint w Z g) :=
        comp_blockSemilocal S _ ⟨w, hw⟩
      have hU : comp F N w (openCellUnipotent F r t (localMatricesHom r t S X)) =
          GeneralLinear.reindex (blockEquiv r t)
            (intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F w) (X ⟨w, hw⟩)) := by
        rw [comp_openCellUnipotent, matrixComponent_localMatricesHom]
        simp only [hw, ↓reduceDIte]
      rw [map_mul, map_mul, map_mul, map_mul, hB, comp_padicBlockSwapSemilocalAway S Z g hw, hU,
        comp_openCellWeyl, map_mul, map_mul, padicBlockSwapPoint, MulEquiv.apply_symm_apply,
        map_mul]
      simp only [mul_one, mul_assoc]
    · have hB : comp F N w (blockSemilocal r t S (fun v =>
            blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
              intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) *
              padicBlockSwapPoint v.1 Z g)) = 1 :=
        comp_semilocalAt_of_notMem N S _ hw
      have hU : comp F N w (openCellUnipotent F r t (localMatricesHom r t S X)) = 1 := by
        rw [comp_openCellUnipotent, matrixComponent_localMatricesHom]
        simp only [hw, ↓reduceDIte, intertwiningUnipotent_zero, map_one]
      simp only [map_mul, hB, hU, padicBlockSwapSemilocalAway, comp_semilocalAt_of_notMem N S _ hw,
        one_mul, mul_one]

end Geometry

section Convergence

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
variable {V W : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (π : Representation ℂ (GeneralLinear m K.Carrier) V)
  (τ : Representation ℂ (GeneralLinear n K.Carrier) W)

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
      ∃ a : ℝ, ∀ (μ : Measure (Matrix (Fin n) (Fin m) K.Carrier)) [μ.IsAddHaarMeasure] (s : ℂ),
        a < s.re → L.shahidiSourceDomain hm hn s π τ μ = ⊤ := by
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
  let : LocallyCompactSpace (Matrix (Fin n) (Fin m) K.Carrier) :=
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

local notation "hm" => Nat.succ_pos r
local notation "hn" => Nat.succ_pos t

private abbrev padicData (v : FinitePlace F) :=
  (CompletionPadic.padicField v).canonicalTopologicalData

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

private theorem modulusScaling (v : FinitePlace F) (μ : Measure (Rect v))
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

/-- An integrand that is a nonzero constant times `b` is integrable exactly when `b` is, with the
constant factored out of the integral. -/
private theorem integral_eq_const_mul {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    (G b : α → ℂ) (c : ℂ) (hc : c ≠ 0) (hb : ∀ x, G x = c * b x) (hG : Integrable G ν) :
    Integrable b ν ∧ ∫ x, G x ∂ν = c * ∫ x, b x ∂ν :=
  ⟨(integrable_const_mul_iff (IsUnit.mk0 c hc) b).mp (hG.congr (ae_of_all _ hb)),
    (integral_congr_ae (ae_of_all _ hb)).trans (integral_const_mul c b)⟩

/-- Integrals for `localBlockSwapMeasure r t v` are the measure ratio times integrals for any
additive Haar measure `μ`. -/
private theorem integral_localBlockSwapMeasure (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] (G : Rect v → ℂ) (hG : Integrable G (localBlockSwapMeasure r t v)) :
    Integrable G μ ∧ ∫ x, G x ∂(localBlockSwapMeasure r t v) =
      ((padicBlockSwapMeasureRatio v μ : ℝ) : ℂ) * ∫ x, G x ∂μ := by
  let ρ := padicBlockSwapMeasureRatio v μ
  have hρ : (ρ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt (padicBlockSwapMeasureRatio_pos v μ))
  have hμ : localBlockSwapMeasure r t v = ρ • μ := localBlockSwapMeasure_eq_smul v μ
  have hGs : Integrable G (ρ • μ) := hμ ▸ hG
  refine ⟨(integrable_smul_measure hρ ENNReal.coe_ne_top).mp hGs, ?_⟩
  rw [hμ, integral_smul_nnreal_measure]
  rfl

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
variable (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (S : Finset (FinitePlace F))

local notation "π₁" v:max => SmoothRep.representation (D.localFactor v)
local notation "π₂" v:max => SmoothRep.representation (Dd.localFactor v)

set_option maxHeartbeats 1000000 in
/-- **The semilocal block-swap integral through Shahidi's operators.** On a right half-plane, for
every `g` and `Z` with integrable semilocal integrand, one finite family of local source
sections `f j v` in the convergence domains of Shahidi's operators at the places `v ∈ S` and
multilinear functionals `Λ j` gives both the pointwise expansion of the twisted section at the
semilocal base point and the semilocal integral in terms of the values of the operators at the
points `padicBlockSwapPoint v Z g`. -/
def PadicSemilocalBlockSwapIntertwiningStatement (μ : ∀ v : S, Measure (Rect v.1))
    [∀ v, (μ v).IsAddHaarMeasure] (φ : AdelicGL F N → ℂ) : Prop :=
  ∃ a : ℝ, ∀ s : ℂ, a < s.re → ∀ (g : AdelicGL F N) (Z : Mat),
    Integrable (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z))
      (Measure.pi fun v : S => localBlockSwapMeasure r t v.1) →
    ∃ (d : ℕ) (f : Fin d → ∀ v : S,
        (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μ v))
      (Λ : Fin d → MultilinearMap ℂ (fun v : S => PairSpace D Dd v.1) ℂ),
      (∀ y : ∀ v : S, FiniteLocalGL F Nv v.1,
        twisted (r := r) (t := t) φ s (blockSemilocal r t S y * padicBlockSwapSemilocalAway S Z g) =
          (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
            ∑ j, Λ j (fun v => (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
              (f j v).val (y v))) ∧
      blockSwapSemilocalIntegral r t S φ s g Z =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 Z g) : ℂ) *
            ((padicBlockSwapMeasureRatio v.1 (μ v) : ℝ) : ℂ)) *
          ∑ j, Λ j (fun v => pairFlip.symm ((padicData v.1).shahidiTargetEval hm hn s
            (π₁ v.1) (π₂ v.1)
            ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
              (modulusScaling v.1 (μ v)) (padicSmooth v.1 (D.localFactor v.1))
              (padicSmooth v.1 (Dd.localFactor v.1)) (f j v))
            (padicBlockSwapPoint v.1 Z g)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Shahidi's finite evaluation law at `v`, for the Haar measure `μ`. -/
private theorem integral_eval_local (s : ℂ) (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] (y : FiniteLocalGL F Nv v) (d : ℕ)
    (f : Fin d → (padicData v).shahidiSourceDomain hm hn s (π₁ v) (π₂ v) μ)
    (Λ : Fin d → Module.Dual ℂ (PairSpace D Dd v))
    (hI : Integrable (fun x => ∑ j, Λ j ((padicData v).shahidiSourceEval hm hn s (π₁ v) (π₂ v)
      (f j).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
        intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) x * y))) μ) :
    ∫ x, ∑ j, Λ j ((padicData v).shahidiSourceEval hm hn s (π₁ v) (π₂ v)
      (f j).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
        intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) x * y)) ∂μ =
      ∑ j, Λ j (pairFlip.symm ((padicData v).shahidiTargetEval hm hn s (π₁ v) (π₂ v)
          ((padicData v).shahidiIntertwining hm hn s (π₁ v) (π₂ v) (modulusScaling v μ)
            (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v)) (f j)) y)) := by
  let π := π₁ v
  let τ := π₂ v
  let hμs := modulusScaling v μ
  let hπ := padicSmooth v (D.localFactor v)
  let hτ := padicSmooth v (Dd.localFactor v)
  let L := padicData v
  let := L.topology
  let := L.valuativeRel
  let := L.localField
  let := L.secondCountableTopology
  let := padicBlockSwapCanonicalBorel v
  let := padicBlockSwapCanonicalHaar v μ
  exact L.shahidiIntertwining_eval_finset hm hn s (π := π) τ (μ := μ) hμs hπ hτ d f y Λ hI

set_option maxHeartbeats 1000000 in
/-- The one-place evaluation law at `v` for the measure `localBlockSwapMeasure r t v`: the
integral of a finite sum of functionals of the source sections along `w u'(x) y` is the sum of
the functionals at the measure ratio times the flipped values of Shahidi's operator at `y`. -/
private theorem hasFiniteEvaluation_local (s : ℂ) (v : FinitePlace F) (μ : Measure (Rect v))
    [μ.IsAddHaarMeasure] (y : FiniteLocalGL F Nv v) (d : ℕ)
    (f : Fin d → (padicData v).shahidiSourceDomain hm hn s (π₁ v) (π₂ v) μ)
    (Λ : Fin d → Module.Dual ℂ (PairSpace D Dd v))
    (hI : Integrable (fun x => ∑ j, Λ j ((padicData v).shahidiSourceEval hm hn s (π₁ v) (π₂ v)
      (f j).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
        intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) x * y)))
      (localBlockSwapMeasure r t v)) :
    ∫ x, ∑ j, Λ j ((padicData v).shahidiSourceEval hm hn s (π₁ v) (π₂ v)
      (f j).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v) *
        intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v) x * y))
      ∂(localBlockSwapMeasure r t v) =
      ∑ j, Λ j (((padicBlockSwapMeasureRatio v μ : ℝ) : ℂ) •
        pairFlip.symm ((padicData v).shahidiTargetEval hm hn s (π₁ v) (π₂ v)
          ((padicData v).shahidiIntertwining hm hn s (π₁ v) (π₂ v) (modulusScaling v μ)
            (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v)) (f j)) y)) := by
  obtain ⟨hIμ, heq⟩ := integral_localBlockSwapMeasure v μ _ hI
  exact heq.trans ((congrArg (fun z => ((padicBlockSwapMeasureRatio v μ : ℝ) : ℂ) * z)
    (integral_eval_local D Dd s v μ y d f Λ hIμ)).trans ((Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun j _ => ((Λ j).map_smul _ _).symm)))

set_option maxHeartbeats 1000000 in
/-- The finite evaluation laws at the places of `S`, combined over the product measure. -/
private theorem integral_semilocal_eval (s : ℂ) (μ : ∀ v : S, Measure (Rect v.1))
    [∀ v, (μ v).IsAddHaarMeasure] (y : ∀ v : S, FiniteLocalGL F Nv v.1) (d : ℕ)
    (f : Fin d → ∀ v : S, (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μ v))
    (Λ : Fin d → MultilinearMap ℂ (fun v : S => PairSpace D Dd v.1) ℂ)
    (hI : Integrable (fun X : ∀ v : S, Rect v.1 => ∑ j, Λ j (fun v =>
        (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) (f j v).val
          (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
            intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) * y v)))
      (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) :
    ∫ X, ∑ j, Λ j (fun v =>
        (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) (f j v).val
          (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
            intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) * y v))
      ∂(Measure.pi fun v : S => localBlockSwapMeasure r t v.1) =
      (∏ v : S, ((padicBlockSwapMeasureRatio v.1 (μ v) : ℝ) : ℂ)) *
        ∑ j, Λ j (fun v => pairFlip.symm ((padicData v.1).shahidiTargetEval hm hn s
          (π₁ v.1) (π₂ v.1)
          ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
            (modulusScaling v.1 (μ v)) (padicSmooth v.1 (D.localFactor v.1))
            (padicSmooth v.1 (Dd.localFactor v.1)) (f j v)) (y v))) := by
  have hloc : ∀ v : S, HasFiniteEvaluation (fun v : S => localBlockSwapMeasure r t v.1)
      (fun v e x => (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1) e.val
        (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
          intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) x * y v))
      (fun v (e : (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μ v)) =>
        ((padicBlockSwapMeasureRatio v.1 (μ v) : ℝ) : ℂ) •
          pairFlip.symm ((padicData v.1).shahidiTargetEval hm hn s (π₁ v.1) (π₂ v.1)
            ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
              (modulusScaling v.1 (μ v)) (padicSmooth v.1 (D.localFactor v.1))
              (padicSmooth v.1 (Dd.localFactor v.1)) e) (y v))) v :=
    fun v d' e Λ' hI' => hasFiniteEvaluation_local D Dd s v.1 (μ v) (y v) d' e Λ' hI'
  exact (integral_sum_multilinear_pi hloc d f Λ hI).trans
    ((Finset.sum_congr rfl fun j _ => (Λ j).map_smul_univ _ _).trans (Finset.mul_sum _ _ _).symm)

set_option maxHeartbeats 1000000 in
/-- The semilocal integral of a kernel that is the product of the determinant characters and a
finite sum of multilinear functionals of source sections along the block-swap cells. -/
private theorem semilocalIntegral_of_kernel (s : ℂ) (μ : ∀ v : S, Measure (Rect v.1))
    [∀ v, (μ v).IsAddHaarMeasure] (φ : AdelicGL F N → ℂ) (g : AdelicGL F N) (Z : Mat) (d : ℕ)
    (f : Fin d → ∀ v : S, (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μ v))
    (Λ : Fin d → MultilinearMap ℂ (fun v : S => PairSpace D Dd v.1) ℂ)
    (hb : ∀ X : ∀ v : S, Rect v.1,
      blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 Z g) : ℂ)) *
          ∑ j, Λ j (fun v => (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
            (f j v).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
              intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) *
              padicBlockSwapPoint v.1 Z g)))
    (hInt : Integrable (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z))
      (Measure.pi fun v : S => localBlockSwapMeasure r t v.1)) :
    blockSwapSemilocalIntegral r t S φ s g Z =
      (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 Z g) : ℂ) *
          ((padicBlockSwapMeasureRatio v.1 (μ v) : ℝ) : ℂ)) *
        ∑ j, Λ j (fun v => pairFlip.symm ((padicData v.1).shahidiTargetEval hm hn s
          (π₁ v.1) (π₂ v.1)
          ((padicData v.1).shahidiIntertwining hm hn s (π₁ v.1) (π₂ v.1)
            (modulusScaling v.1 (μ v)) (padicSmooth v.1 (D.localFactor v.1))
            (padicSmooth v.1 (Dd.localFactor v.1)) (f j v))
          (padicBlockSwapPoint v.1 Z g))) := by
  have hc : (∏ v : S,
      (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 Z g) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _
  have hpair := integral_eq_const_mul
    (ν := Measure.pi fun v : S => localBlockSwapMeasure r t v.1)
    (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z))
    (fun X : ∀ v : S, Rect v.1 => ∑ j, Λ j (fun v =>
      (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
        (f j v).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
          intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) *
          padicBlockSwapPoint v.1 Z g)))
    (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 Z g) : ℂ))
    hc hb
  have hI2 : Integrable (fun X => blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z))
      (Measure.pi fun v : S => localBlockSwapMeasure r t v.1) := hInt
  have hres := hpair hI2
  unfold blockSwapSemilocalIntegral
  refine hres.2.trans ((congrArg (fun z => (∏ v : S,
      (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 Z g) : ℂ)) * z)
    (integral_semilocal_eval D Dd S s μ (fun v => padicBlockSwapPoint v.1 Z g) d f Λ hres.1)).trans
      ?_)
  exact ((congrArg (· * _) Finset.prod_mul_distrib).trans (mul_assoc _ _ _)).symm

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The semilocal block-swap integral of `φ` in terms of Shahidi's operators. -/
theorem padicSemilocalBlockSwapIntertwining {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hconv : ∀ v ∈ S, (padicData v).ShahidiIntertwiningConvergenceStatement.{u, w} hm hn)
    (hπ₁ : ∀ v ∈ S, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v)) (π₁ v).asModule)
    (hπ₂ : ∀ v ∈ S, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v ∈ S,
      IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v)) (π₂ v).asModule)
    (μ : ∀ v : S, Measure (Rect v.1)) [∀ v, (μ v).IsAddHaarMeasure] :
    PadicSemilocalBlockSwapIntertwiningStatement D Dd S μ φ := by
  have hHalf : ∀ v : S, ∃ a : ℝ, ∀ s : ℂ, a < s.re →
      (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μ v) = ⊤ := by
    intro v
    let K := CompletionPadic.padicField v.1
    let L := padicData v.1
    let π := π₁ v.1
    let τ := π₂ v.1
    have hπ := padicAdmissible v.1 (D.localFactor v.1) (hπ₁ v.1 v.2)
    have hτ := padicAdmissible v.1 (Dd.localFactor v.1) (hπ₂ v.1 v.2)
    have hc := hconv v.1 v.2
    have hs₁ := hπ₁simple v.1 v.2
    have hs₂ := hπ₂simple v.1 v.2
    let := L.topology
    let := L.valuativeRel
    let := L.localField
    let := L.secondCountableTopology
    let := padicBlockSwapCanonicalBorel v.1
    let := padicBlockSwapCanonicalHaar v.1 (μ v)
    obtain ⟨a, ha⟩ := shahidi_convergence_addHaar K hm hn π τ hc hπ hs₁ hτ hs₂
    exact ⟨a, ha (μ v)⟩
  choose a ha using hHalf
  refine ⟨∑ v, |a v|, fun s hs g Z hInt => ?_⟩
  have hsv (v : S) : a v < s.re :=
    lt_of_le_of_lt ((le_abs_self (a v)).trans
      (Finset.single_le_sum (fun w _ => abs_nonneg (a w)) (Finset.mem_univ v))) hs
  have hR1 : PadicSemilocalSectionExpansionStatement D Dd S φ s
      (padicBlockSwapSemilocalAway S Z g) :=
    exists_padic_semilocal_sections D Dd S hφ hspan s (padicBlockSwapSemilocalAway S Z g)
      (fun v hv => comp_padicBlockSwapSemilocalAway S Z g hv)
  unfold PadicSemilocalSectionExpansionStatement at hR1
  obtain ⟨d, f, Λ, hf⟩ := hR1
  let f' (j : Fin d) (v : S) :
      (padicData v.1).shahidiSourceDomain hm hn s (π₁ v.1) (π₂ v.1) (μ v) :=
    ⟨f j v, (ha v s (hsv v)).symm ▸ Submodule.mem_top⟩
  refine ⟨d, f', Λ, hf, ?_⟩
  have hb (X : ∀ v : S, Rect v.1) :
      blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (padicBlockSwapPoint v.1 Z g) : ℂ)) *
          ∑ j, Λ j (fun v => (padicData v.1).shahidiSourceEval hm hn s (π₁ v.1) (π₂ v.1)
            (f' j v).val (blockWeyl (r + 1) (t + 1) (FiniteCompletion F v.1) *
              intertwiningUnipotent (r + 1) (t + 1) (FiniteCompletion F v.1) (X v) *
              padicBlockSwapPoint v.1 Z g)) := by
    refine (blockSwapTwistedKernel_localMatricesHom S Z g φ s X).trans ((hf _).trans ?_)
    refine congrArg (· * _) (Finset.prod_congr rfl fun v _ => ?_)
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (determinantTwist_blockSwap v.1 s (X v) (padicBlockSwapPoint v.1 Z g))
  exact semilocalIntegral_of_kernel D Dd S s μ φ g Z d f' Λ hb hInt

end Langlands.Global.CuspidalPairEisenstein.Semilocal
