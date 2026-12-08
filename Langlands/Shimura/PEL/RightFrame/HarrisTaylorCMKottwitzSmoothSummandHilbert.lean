import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothLevelFiniteVectors
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFullRealConstituent

/-! # The Hilbert realization of a compact-finite smooth spectral summand -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open KottwitzGlobal KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem continuous_inverseCharacter {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →* ℂˣ) (h : Continuous χ) : Continuous (χ⁻¹ : G →* ℂˣ) :=
  continuous_inv.comp h

private theorem complexification_linearMap_ext {H B : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup B] [Module ℂ B]
    (f g : ℂ ⊗[ℝ] H →ₗ[ℂ] B) (h : ∀ X : H, f ((1 : ℂ) ⊗ₜ[ℝ] X) = g ((1 : ℂ) ⊗ₜ[ℝ] X)) :
    f = g := by
  apply LinearMap.ext
  intro X
  induction X using TensorProduct.inductionOn with
  | tmul c Y =>
    have hc : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, f.map_smul, g.map_smul, h]
  | add X Y hX hY =>
    rw [f.map_add, g.map_add, hX, hY]

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Form" => D.rationalCharacterFunctions C (D.positiveRealScalarStabilizer C) χ₊
local notation "Level" => CMHarrisSmoothLevel D C χ₊ J.toSubgroup
local notation "κ" => cmHarrisSmoothLevelKAction D C χ₊ J.toSubgroup
local notation "Ffin" => (cmHarrisSmoothLevelFinite D C χ J).toSubmodule

private local instance : AddCommGroup Level := @Submodule.addCommGroup ℂ Form _ _ _ (Level)
private local instance : Module ℂ Level := @Submodule.module ℂ Form _ _ _ (Level)
private local instance : AddCommGroup Ffin := @Submodule.addCommGroup ℂ Level _ _ _ Ffin
private local instance : Module ℂ Ffin := @Submodule.module ℂ Level _ _ _ Ffin

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands)

local notation "V" => Lp ℂ 2 ν
local notation "Pj" => (P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup : Submodule ℂ V)
local notation "Kact" => D.kottwitzQuotientCompactRepresentation C χ ν hν.right_invariant
local notation "αj" => quotientLevelSummandRealAction σ μH ν hν S P J

/-- The full compact action on the finite-level part of a Hilbert summand, with the
inverse central character on positive scalars. -/
def quotientLevelSummandCompactRepresentation : Representation ℂ (D.archimedeanCentralizer C) Pj :=
  (linearRepresentation (extendNormOneAction σ χ⁻¹ αj)).comp (D.archimedeanCentralizer C).subtype

local notation "κP" => quotientLevelSummandCompactRepresentation D C χ J μH ν hν S P
local notation "Pfin" => (FiniteVectors.subrepresentation κP).toSubmodule

/-- Inclusion of the finite-level Hilbert summand intertwines the full compact action. -/
def quotientLevelSummandCompactInclusion : Representation.IntertwiningMap κP Kact :=
  ⟨(Pj).subtype, fun _ => LinearMap.ext fun _ => rfl⟩

variable (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))
  [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  (hχ : Continuous χ)
  (hsm : HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C
      (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P J)))

local notation "j" => smoothLevelL2 D C χ J hJ ν
local notation "jfin" => cmHarrisSmoothLevelFiniteL2 D C χ J hJ ν
local notation "b" => smoothLevelL2CompactIntertwiner D C χ J hJ ν hν.right_invariant
local notation "incP" => quotientLevelSummandCompactInclusion D C χ J μH ν hν S P
local notation "projF" => cmHarrisSmoothLevelFiniteProjection D C χ J hJ μH ν hν S P hχ hsm
local notation "N" => cmHarrisSmoothLevelSpectralSummand D C χ J hJ μH ν hν S P hχ hsm

private local instance : CompleteSpace P.val := (S.closed P).completeSpace_coe
private local instance : AddCommGroup N := @Submodule.addCommGroup ℂ Ffin _ _ _ N
private local instance : Module ℂ N := @Submodule.module ℂ Ffin _ _ _ N

private def smoothSpectralToHilbert : N →ₗ[ℂ] Pfin := by
  let T : N →ₗ[ℂ] V := (jfin).comp (N).subtype
  have hT (a : N) : T a ∈ Pj := by
    refine ⟨?_, fun g hg => smoothLevelL2_fixed D C χ J hJ ν hν.right_invariant a.val.val hg⟩
    have ha : a.val ∈ (projF).range := a.prop
    obtain ⟨ψ, hψ⟩ := ha
    change jfin a.val ∈ P.val
    rw [← hψ, cmHarrisSmoothLevelFiniteL2_projection]
    exact P.val.starProjection_apply_mem _
  let Tj := T.codRestrict (Pj) hT
  refine Tj.codRestrict Pfin fun a => ?_
  have hf : FiniteVectors.IsFiniteVector κ a.val.val := a.val.prop
  have ha : FiniteVectors.IsFiniteVector Kact ((incP) (Tj a)) := hf.map b
  exact (FiniteVectors.isFiniteVector_map_iff incP (Submodule.subtype_injective _) (Tj a)).mp ha

/-- The Hilbert realization identifies a smooth spectral summand with the compact-finite
vectors in the corresponding finite-level Hilbert summand. -/
def cmHarrisSmoothLevelSpectralHilbertEquiv : N ≃ₗ[ℂ] Pfin := by
  let T := smoothSpectralToHilbert D C χ J μH ν hν S P hJ hχ hsm
  refine LinearEquiv.ofBijective T ⟨?_, ?_⟩
  · intro a a' h
    apply Subtype.ext
    apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
    exact congrArg (fun w : Pfin => w.val.val) h
  · intro w
    have hw : FiniteVectors.IsFiniteVector κP w.val := w.prop
    have hwK : FiniteVectors.IsFiniteVector Kact w.val.val := hw.map incP
    obtain ⟨ψ, hψ⟩ := exists_smoothLevel_of_summand D C χ μH ν hν S P J hJ hχ hsm w.val hwK
    have hk : FiniteVectors.IsFiniteVector Kact (b ψ) := by
      change FiniteVectors.IsFiniteVector Kact (j ψ)
      rw [hψ]
      exact hwK
    let ψf : Ffin := ⟨ψ,
      (FiniteVectors.isFiniteVector_map_iff b (smoothLevelL2_injective D C χ J hJ ν) ψ).mp hk⟩
    let ψN : N := ⟨projF ψf, ⟨ψf, rfl⟩⟩
    refine ⟨ψN, Subtype.ext (Subtype.ext ?_)⟩
    change jfin (projF ψf) = w.val.val
    rw [cmHarrisSmoothLevelFiniteL2_projection]
    change P.val.starProjection (j ψ) = w.val.val
    rw [hψ]
    exact (Submodule.starProjection_eq_self_iff (K := P.val)).mpr w.val.prop.1

omit [IsCMField F] in
theorem cmHarrisSmoothLevelSpectralHilbertEquiv_coe (a : N) :
    (cmHarrisSmoothLevelSpectralHilbertEquiv D C χ J μH ν hν S P hJ hχ hsm a).val.val =
      jfin a.val :=
  rfl

section MultiplicityTensor

open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

variable [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)] [μH.IsHaarMeasure]
  (μ₁ : Measure (normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
  (μf : Measure (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) [μf.IsHaarMeasure]
  (hvol : μf (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) = 1)
  (hμ : Measure.map (orbitProductCoordinates D.rationalInvolution) (μ₁.prod μf) = μH)
  (W : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace W] (hWP : W ≤ P.val)
  (hWJ : W ≤ quotientLevelFixed D.rationalInvolution μH ν hν J.toSubgroup) (hW₀ : W ≠ ⊥)
  (hW : ∀ (a : normOne D.rationalInvolution), ∀ x ∈ W,
    quotientRealAction D.rationalInvolution μH ν hν a x ∈ W)
  (hWirr : ∀ B : Submodule ℂ (Lp ℂ 2 ν), B ≤ W → IsClosed (B : Set (Lp ℂ 2 ν)) →
    (∀ (a : normOne D.rationalInvolution), ∀ x ∈ B,
      quotientRealAction D.rationalInvolution μH ν hν a x ∈ B) → B = ⊥ ∨ B = W)
  (w₀ : W) (hw₀ : ‖w₀‖ = 1) (s : ℂ)
  (hs : HasDerivAt (fun t => (χ⁻¹
    (scalarCentral D.rationalInvolution (positiveRealScalarExp t).val) : ℂ)) s 0)

local notation "α" => quotientRealAction σ μH ν hν
local notation "hα" => inner_quotientRealAction σ μH ν hν
local notation "rW" => restrictAction α W hW
local notation "M" => multiplicitySpace α Pj W hW hα hWirr w₀ hw₀
local notation "QW" => fullRealRepresentationAtLevel D C χ⁻¹ s μH ν hν J hJ W
  hWJ hW₀ hW hWirr (continuous_inverseCharacter χ hχ) hs
local notation "Wfin" => (QW).finitePart.toSubmodule
local notation "ρW" => (linearRepresentation (QW).action).comp (D.archimedeanCentralizer C).subtype
local notation "κW" => (QW).compactAction
local notation "κN" => cmHarrisSmoothLevelSpectralSummandCompact D C χ J hJ μH ν hν S P hχ hsm
local notation "δN" => cmHarrisSmoothLevelSpectralSummandLie D C χ J hJ μH ν hν S P hχ hsm
local notation "K∞" => D.archimedeanCentralizer C
local notation "ρT" => Representation.tprod ρW (1 : Representation ℂ K∞ M)
local notation "ρV" => extendNormOneAction σ χ⁻¹ α
local notation "e" => quotientLevelSummandTensorEquiv σ μH ν hν S P J hJ μ₁ μf hvol hμ W
  hWP hW hWirr w₀ hw₀
local notation "eH" => cmHarrisSmoothLevelSpectralHilbertEquiv D C χ J μH ν hν S P hJ hχ hsm

private local instance : CompleteSpace Pj :=
  ((S.closed P).inter (isClosed_quotientLevelFixed σ μH ν hν J.toSubgroup)).completeSpace_coe

private def levelMultiplicityEvaluation (m : M) : W →L[ℂ] V :=
  (lift α Pj W hW hα hWirr w₀ hw₀ m).val

local notation "ev(" m ")" => levelMultiplicityEvaluation D J μH ν hν S P W hW hWirr w₀ hw₀ m

omit [IsCMField F] [IsScalarTower E F A] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
private theorem levelMultiplicityEvaluation_real (m : M) (g : D.rationalInvolution.Points ℝ) (w : W) :
    ev(m) (extendNormOneAction σ χ⁻¹ rW g w) = ρV g (ev(m) w) := by
  have hr := (mem_intertwiners.mp (lift_mem α Pj W hW hα hWirr w₀ hw₀ m)).2
  rw [extendNormOneAction_apply, extendNormOneAction_apply]
  change ev(m) ((χ⁻¹ (scalarCentral σ (scale σ g)) : ℂ) • rW (normalized σ g) w) =
    (χ⁻¹ (scalarCentral σ (scale σ g)) : ℂ) • α (normalized σ g) (ev(m) w)
  rw [map_smul]
  exact congrArg ((χ⁻¹ (scalarCentral σ (scale σ g)) : ℂ) • ·) (hr (normalized σ g) w)

include hWP hvol hμ in
omit [IsCMField F] [IsScalarTower E F A] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
private theorem levelTensorEquiv_evaluation (w : W) (m : M) :
    (e (w ⊗ₜ m) : V) = ev(m) w := by
  rw [quotientLevelSummandTensorEquiv_tmul, evalAt_apply]
  rfl

omit [IsCMField F] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
private theorem levelTensorEquiv_compact (k : K∞) (v : W ⊗[ℂ] M) :
    e (ρT k v) = κP k (e v) := by
  refine LinearMap.congr_fun (f := (e).toLinearMap.comp (ρT k))
    (g := (κP k).comp (e).toLinearMap) ?_ v
  apply TensorProduct.ext'
  intro w m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply]
  apply Subtype.ext
  change (e (extendNormOneAction σ χ⁻¹ rW k.val w ⊗ₜ m) : V) = ρV k.val (e (w ⊗ₜ m))
  rw [levelTensorEquiv_evaluation, levelTensorEquiv_evaluation]
  exact levelMultiplicityEvaluation_real D χ J μH ν hν S P W hW hWirr w₀ hw₀ m k.val w

private def levelFiniteTensorEquiv : Wfin ⊗[ℂ] M ≃ₗ[ℂ] Pfin :=
  (FiniteVectors.tensorTrivialEquiv ρW M).toLinearEquiv.trans
    (FiniteVectors.linearEquivOfIntertwines e
      (levelTensorEquiv_compact D C χ J μH ν hν S P hJ hχ μ₁ μf hvol hμ W hWP
        hWJ hW₀ hW hWirr w₀ hw₀ s hs))

local notation "eK" => levelFiniteTensorEquiv D C χ J μH ν hν S P hJ hχ μ₁ μf hvol hμ W hWP
  hWJ hW₀ hW hWirr w₀ hw₀ s hs

/-- A compact-finite smooth summand is the tensor of the differentiated real
constituent with the finite-level multiplicity space. -/
def cmHarrisSmoothLevelSpectralTensorEquiv : Wfin ⊗[ℂ] M ≃ₗ[ℂ] N :=
  (eK).trans (eH).symm

local notation "eS" => cmHarrisSmoothLevelSpectralTensorEquiv D C χ J μH ν hν S P hJ hχ hsm
  μ₁ μf hvol hμ W hWP hWJ hW₀ hW hWirr w₀ hw₀ s hs

omit [IsCMField F] in
theorem cmHarrisSmoothLevelSpectralTensorEquiv_L2 (v : Wfin ⊗[ℂ] M) :
    jfin ((eS v).val) = (e ((Wfin).subtype.rTensor M v) : V) := by
  have he := (eH).apply_symm_apply (eK v)
  exact congrArg (fun w : Pfin => w.val.val) he

private theorem spectralTensorEquiv_L2_tmul (w : Wfin) (m : M) :
    jfin ((eS (w ⊗ₜ m)).val) = ev(m) w.val := by
  rw [cmHarrisSmoothLevelSpectralTensorEquiv_L2, LinearMap.rTensor_tmul, levelTensorEquiv_evaluation]
  rfl

local notation "eval_tmul" => spectralTensorEquiv_L2_tmul D C χ J μH ν hν S P hJ hχ hsm
  μ₁ μf hvol hμ W hWP hWJ hW₀ hW hWirr w₀ hw₀ s hs

local notation "κT" => Representation.tprod κW (1 : Representation ℂ K∞ M)
local notation "δT" => lieTensorRepresentation (QW).lie (0 : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ M)

theorem cmHarrisSmoothLevelSpectralTensorEquiv_compact (k : K∞) (v : Wfin ⊗[ℂ] M) :
    eS (κT k v) = κN k (eS v) := by
  refine LinearMap.congr_fun (f := (eS).toLinearMap.comp (κT k))
    (g := (κN k).comp (eS).toLinearMap) ?_ v
  apply TensorProduct.ext'
  intro w m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply]
  apply Subtype.ext
  apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
  let a : N := eS (w ⊗ₜ m)
  have ha := smoothLevelL2_compact D C χ J hJ ν hν.right_invariant k a.val.val
  calc
    jfin ((eS (κW k w ⊗ₜ m)).val) = ev(m) (κW k w).val := eval_tmul (κW k w) m
    _ = ρV k.val (ev(m) w.val) :=
      levelMultiplicityEvaluation_real D χ J μH ν hν S P W hW hWirr w₀ hw₀ m k.val w.val
    _ = ρV k.val (jfin a.val) := (congrArg (fun x : V => ρV k.val x) (eval_tmul w m)).symm
    _ = j (κ k a.val.val) := ha.symm

set_option maxHeartbeats 1300000 in
theorem cmHarrisSmoothLevelSpectralTensorEquiv_lie (X : D.complexLieAlgebra) (v : Wfin ⊗[ℂ] M) :
    eS (δT X v) = δN X (eS v) := by
  have hreal (Y : D.realLieAlgebra) (z : Wfin ⊗[ℂ] M) :
      eS (δT ((1 : ℂ) ⊗ₜ[ℝ] Y) z) = δN ((1 : ℂ) ⊗ₜ[ℝ] Y) (eS z) := by
    let X₀ := (1 : ℂ) ⊗ₜ[ℝ] Y
    refine LinearMap.congr_fun (f := (eS).toLinearMap.comp (δT X₀))
      (g := (δN X₀).comp (eS).toLinearMap) ?_ z
    apply TensorProduct.ext'
    intro w m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, lieTensorRepresentation_tmul,
      zero_apply, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
    apply Subtype.ext
    apply cmHarrisSmoothLevelFiniteL2_injective D C χ J hJ ν
    let g (t : ℝ) := D.pointsExp C (t • Y)
    let a : N := eS (w ⊗ₜ m)
    have hd := ((ev(m)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((QW).differentiates Y w)
    change HasDerivAt (fun t => ev(m) (extendNormOneAction σ χ⁻¹ rW (g t) w.val))
      (ev(m) ((QW).lie X₀ w).val) 0 at hd
    have heq (t : ℝ) : ρV (g t) (jfin a.val) =
        ev(m) (extendNormOneAction σ χ⁻¹ rW (g t) w.val) :=
      (congrArg (fun x : V => ρV (g t) x) (eval_tmul w m)).trans
        (levelMultiplicityEvaluation_real D χ J μH ν hν S P W hW hWirr w₀ hw₀ m (g t) w.val).symm
    have hd' := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
    exact (eval_tmul ((QW).lie X₀ w) m).trans
      (hd'.unique (hasDerivAt_smoothLevelL2 D C χ J hJ ν hν.right_invariant hχ Y a.val.val))
  let left : D.complexLieAlgebra →ₗ[ℂ] N :=
    (eS).toLinearMap.comp ((LinearMap.applyₗ v).comp (δT).toLinearMap)
  let right : D.complexLieAlgebra →ₗ[ℂ] N :=
    (LinearMap.applyₗ (eS v)).comp (δN).toLinearMap
  exact LinearMap.congr_fun (complexification_linearMap_ext left right (fun Y => hreal Y v)) X

end MultiplicityTensor

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
