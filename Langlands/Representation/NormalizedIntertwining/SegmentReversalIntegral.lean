import Langlands.HarmonicAnalysis.SmoothWeakFubini
import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.Representation.NormalizedIntertwining.InversionWeakIntegral
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps
import Langlands.Representation.NormalizedIntertwining.SegmentReversalMatrices
import Langlands.Representation.NormalizedIntertwining.SegmentReversalStages
import Langlands.Representation.NormalizedIntertwining.WeylPairingCovariance
import Langlands.Representation.Plancherel.NestedStandardIntertwiningIntegral
import Langlands.Representation.Tensor.SmoothDualSurjectivityProof
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weak integrals for simultaneous segment reversal

The segment reversal in Mœglin and Waldspurger, §I.8, integrates over a
product of inversion radicals. The finite product integral is evaluated
with the smooth tensor dual and scalar Fubini.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory Parabolic
open scoped TensorProduct

section ProductIntegral

variable {I : Type*} [Fintype I] {G X V : I → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

private theorem hasIntegral_tprod (ρ : ∀ i, Representation ℂ (G i) (V i))
    (hadm : ∀ i, IsAdmissible (ρ i))
    (hcof : ∀ i (K : OpenSubgroup (G i)), ∃ L : OpenSubgroup (G i),
      IsCompact (L : Set (G i)) ∧ L ≤ K)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → V i) (v : ∀ i, V i)
    (h : ∀ i, SmoothWeakIntegral.HasIntegral (ρ i) (μ i) (f i) (v i)) :
    SmoothWeakIntegral.HasIntegral (FiniteTensor.external ρ) (Measure.pi μ)
      (fun x => PiTensorProduct.tprod ℂ (fun i => f i (x i))) (PiTensorProduct.tprod ℂ v) := by
  intro ℓ
  obtain ⟨L, rfl⟩ := FiniteTensor.smoothDualTensorMap_surjective ρ hadm hcof ℓ
  let T : (⨂[ℂ] i, SmoothDual (ρ i)) →ₗ[ℂ]
      ((⨂[ℂ] i, V i) →ₗ[ℂ] ℂ) :=
    (smoothDualPairing (FiniteTensor.external ρ)).comp
      (FiniteTensor.smoothDualTensorMap ρ)
  let U (x : ∀ i, X i) : ⨂[ℂ] i, V i :=
    PiTensorProduct.tprod ℂ (fun i => f i (x i))
  change Integrable (fun x => T L (U x)) (Measure.pi μ) ∧
    (∫ x, T L (U x) ∂Measure.pi μ) = T L (PiTensorProduct.tprod ℂ v)
  induction L using PiTensorProduct.induction_on with
  | smul_tprod c l =>
    let g (i : I) (x : X i) := (l i).val (f i x)
    have he (w : ∀ i, V i) :
        T (c • PiTensorProduct.tprod ℂ l)
            (PiTensorProduct.tprod ℂ w) = c * ∏ i, (l i).val (w i) := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact congrArg (c * ·) (FiniteTensor.smoothDualTensorMap_tprod_apply ρ l w)
    simp only [U, he]
    refine ⟨(Integrable.fintype_prod_dep fun i => (h i (l i)).1).const_mul c, ?_⟩
    rw [integral_const_mul, integral_fintype_prod_eq_prod g]
    exact congrArg (c * ·) (Finset.prod_congr rfl fun i _ => (h i (l i)).2)
  | add L₁ L₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    exact ⟨h₁.1.add h₂.1, (integral_add h₁.1 h₂.1).trans (congrArg₂ (· + ·) h₁.2 h₂.2)⟩

end ProductIntegral

section Reversal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  [MeasurableSpace F.Carrier]

local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T k π
local notation "X₀" => fun i => InversionCoordinates (S₀ i) Fin.revPerm → F.Carrier

set_option maxHeartbeats 1500000 in
private theorem hasIntegral_segmentTensor
    (μ : Measure F.Carrier) [SigmaFinite μ]
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (hπ : letI := T.topology; ∀ i, (π i).IsAdmissible)
    (f : ∀ i : Fin m, X₀ i → BlockTensor T (S₀ i) (fun _ => π i))
    (v : ∀ i : Fin m, BlockTensor T (S₀ i) (fun _ => π i))
    (h : letI := T.topology; letI := isTopologicalRing T
      ∀ i : Fin m, SmoothWeakIntegral.HasIntegral
        (embeddedInducing T (S₀ i) (fun _ => π i) (a i)).representation
        (Measure.pi fun _ => μ) (f i) (v i)) :
    letI := T.topology
    letI := isTopologicalRing T
    SmoothWeakIntegral.HasIntegral
      (embeddedInducing T B₀ ρ₀ (segmentParametersWithOffsets k a t)).representation
      (Measure.pi fun i => Measure.pi fun _ : InversionCoordinates (S₀ i) Fin.revPerm => μ)
      (fun x => (segmentTensorRegroup T n k π).symm
        (PiTensorProduct.tprod ℂ (fun i => f i (x i))))
      ((segmentTensorRegroup T n k π).symm (PiTensorProduct.tprod ℂ v)) := by
  let := T.topology
  let := isTopologicalRing T
  let A (i : Fin m) := leviTensor T (S₀ i) (fun _ => π i) (fun j => a i j + t i)
  let μᵢ (i : Fin m) : Measure (X₀ i) := Measure.pi fun _ => μ
  let r := segmentTensorRegroup T n k π
  let z (x : ∀ i : Fin m, X₀ i) := PiTensorProduct.tprod ℂ (fun i => f i (x i))
  let v₀ := PiTensorProduct.tprod ℂ v
  have hA (i : Fin m) : (A i).IsAdmissible := by
    apply FiniteTensor.isAdmissible_external
    intro j
    let c := a i j + t i
    exact (SmoothRep.isAdmissible_twist_iff (T.determinantComplexPower (n i + 1) c)
      (T.isOpen_ker_determinantComplexPower (n i + 1) c) (π i)).mpr (hπ i)
  have hc (i : Fin m) : ∀ K : OpenSubgroup ((S₀ i).Levi F.Carrier),
      ∃ L : OpenSubgroup ((S₀ i).Levi F.Carrier),
        IsCompact (L : Set ((S₀ i).Levi F.Carrier)) ∧ L ≤ K := by
    let := T.leviNonarchimedean (S₀ i)
    let := T.leviLocallyCompactSpace (S₀ i)
    exact Aubert.General.compactOpenCofinal_of_nonarchimedean _
  have hi (i : Fin m) :
      SmoothWeakIntegral.HasIntegral (A i).representation (μᵢ i) (f i) (v i) := by
    let e := ((S₀ i).leviEquivContinuous F.Carrier).symm
    apply (SmoothWeakIntegral.hasIntegral_comp_continuousMulEquiv_iff
      (A i).representation e (μᵢ i) (f i) (v i)).mp
    exact (hasIntegral_embeddedInducing_add_const_iff (T := T) (B := S₀ i)
      (π := fun _ => π i) (μᵢ i) (a i) (t i) (f := f i) (v := v i)).mpr (h i)
  let ρ := FiniteTensor.external (fun i => (A i).representation)
  let e := refinedLeviEquivContinuous F.Carrier C₀ S₀
  let ρ' := RefinedInductionTensor.inducingRepresentation F T C₀ S₀ A
  have he : ρ'.comp e.toMonoidHom = ρ := by
    apply MonoidHom.ext
    intro g
    change ρ (e.symm (e g)) = ρ g
    rw [e.symm_apply_apply]
  have hp : SmoothWeakIntegral.HasIntegral ρ' (Measure.pi μᵢ) z v₀ := by
    apply (SmoothWeakIntegral.hasIntegral_comp_continuousMulEquiv_iff
      ρ' e (Measure.pi μᵢ) z v₀).mp
    rw [he]
    exact hasIntegral_tprod (fun i => (A i).representation) hA hc μᵢ f v hi
  let E := segmentInducingEquiv T n k π a t
  let τ := (leviTensor T B₀ ρ₀ (segmentParametersWithOffsets k a t)).representation
  let d := ((B₀).leviRefinementEquivContinuous C₀ S₀ (segmentPosition k)
    (segmentStageRank n k) F.Carrier).symm
  have ht : SmoothWeakIntegral.HasIntegral τ (Measure.pi μᵢ) (fun x => r.symm (z x))
      (r.symm v₀) :=
    (SmoothWeakIntegral.hasIntegral_comp_continuousMulEquiv_iff
      τ d (Measure.pi μᵢ) (fun x => r.symm (z x)) (r.symm v₀)).mp
      (hp.map E.symm.toIntertwiningMap)
  exact (SmoothWeakIntegral.hasIntegral_comp_continuousMulEquiv_iff
    τ ((B₀).leviEquivContinuous F.Carrier).symm (Measure.pi μᵢ)
    (fun x => r.symm (z x)) (r.symm v₀)).mpr ht

omit [MeasurableSpace F.Carrier] in
private theorem determinantNorm_forwardRadicalPoint {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) (x : InversionCoordinates B σ → F.Carrier) :
    T.determinantNorm N (forwardRadicalPoint B σ x) = 1 := by
  have hr : GeneralLinear.determinant (inversionRadical B σ x) = 1 := by
    apply Units.ext
    exact (permutedShape B σ).det_radicalMatrix F.Carrier _
  let q := weylRepresentative (F := F) B σ
  change T.determinantNorm N (q⁻¹ * inversionRadical B σ x * q) = 1
  have h : T.determinantNorm N (inversionRadical B σ x) = 1 := by
    change T.normalizedAbsUnits (GeneralLinear.determinant (inversionRadical B σ x)) = 1
    rw [hr, map_one]
  rw [map_mul, map_mul, map_inv, h, mul_one, inv_mul_cancel]

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Apply outer Levi covariance and evaluate the inner functions at one. -/
def segmentTensorAtLevi
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ) (b : (C₀).Levi F.Carrier) :
    BlockTensor T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ] BlockTensor T B₀ ρ₀ :=
  let := T.topology
  let D := segmentInnerBlocks T n k π a
  let ρ : Representation ℂ ((C₀).Levi F.Carrier) (BlockTensor T C₀ D) :=
    (leviTensor T C₀ D t).representation
  (segmentTensorEvaluation T n k π a).comp (ρ b)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1500000 in
omit [MeasurableSpace F.Carrier] in
theorem segmentTensorAtLevi_tprod
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (b : (C₀).Levi F.Carrier)
    (hb : ∀ i, T.determinantNorm ((C₀).size i) (b i) = 1)
    (v : ∀ i : Fin m, segmentInnerBlocks T n k π a i) :
    segmentTensorAtLevi T n k π a t b (PiTensorProduct.tprod ℂ v) =
      (segmentTensorRegroup T n k π).symm
        (PiTensorProduct.tprod ℂ (fun i =>
          inducedEval (B := S₀ i) (π := fun _ => π i) (s := a i) (v i) (b i))) := by
  let := T.topology
  let D := segmentInnerBlocks T n k π a
  let ξ := twistedBlocks T C₀ D t
  change segmentTensorEvaluation T n k π a
    ((leviTensor T C₀ D t).representation b (PiTensorProduct.tprod ℂ v)) = _
  have htw (i : Fin m) : (ξ i).representation (b i) (v i) =
      (D i).representation (b i) (v i) := by
    change (T.determinantComplexPower ((C₀).size i) (t i) (b i) : ℂ) •
      (D i).representation (b i) (v i) = (D i).representation (b i) (v i)
    rw [T.determinantComplexPower_apply, hb i]
    simp
  have h : (leviTensor T C₀ D t).representation b (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i => (D i).representation (b i) (v i)) :=
    (FiniteTensor.external_tprod (fun i => (ξ i).representation) b v).trans
      (congrArg (PiTensorProduct.tprod ℂ) (funext htw))
  have he (i : Fin m) :
      inducedEval (B := S₀ i) (π := fun _ => π i) (s := a i)
        ((D i).representation (b i) (v i)) 1 =
      inducedEval (B := S₀ i) (π := fun _ => π i) (s := a i) (v i) (b i) := by
    change inducedEval (B := S₀ i) (π := fun _ => π i) (s := a i) (v i) (1 * b i) =
      inducedEval (B := S₀ i) (π := fun _ => π i) (s := a i) (v i) (b i)
    rw [one_mul]
  exact (congrArg (segmentTensorEvaluation T n k π a) h).trans
    ((segmentTensorEvaluation_tprod T n k π a (fun i => (D i).representation (b i) (v i))).trans
      (congrArg ((segmentTensorRegroup T n k π).symm : _ → _)
        (congrArg (PiTensorProduct.tprod ℂ) (funext he))))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
omit [MeasurableSpace F.Carrier] in
theorem segmentTensorAtLevi_eval
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (f : induced T C₀ (segmentInnerBlocks T n k π a) t)
    (b : (C₀).Levi F.Carrier) (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier)
    (hb : ∀ i, T.determinantNorm ((C₀).size i) (b i) = 1) :
    segmentTensorEvaluation T n k π a (inducedEval f ((C₀).leviEmbedding F.Carrier b * g)) =
      segmentTensorAtLevi T n k π a t b (inducedEval f g) := by
  have hb' : T.leviHalfModulus C₀ b = 1 :=
    (T.leviHalfModulus_eq_one C₀ b).mpr
      (T.normOneLevi_le_ker_leviModulus C₀ ((T.mem_normOneLevi C₀ b).mpr hb))
  simpa only [segmentTensorAtLevi, LinearMap.comp_apply, hb', Units.val_one, one_smul] using
    (congrArg (segmentTensorEvaluation T n k π a) (inducedEval_levi_mul f b g))

local notation "D₀" => segmentLocalBlocks T n k π

/-- Intertwining maps reversing the copies within each segment. -/
abbrev SegmentLocalReversal (a : ∀ i, Fin (k i + 1) → ℂ) :=
  ∀ i : Fin m, InducedMap T (S₀ i) (D₀ i) (a i)
    (B' := permutedShape (S₀ i) Fin.revPerm)
    (permutedBlocks Fin.revPerm (D₀ i)) (permutedParameter Fin.revPerm (a i))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Evaluate a local reversal at its Weyl representative in source tensor order. -/
def segmentReversalBlockValue (a : ∀ i, Fin (k i + 1) → ℂ)
    (A : SegmentLocalReversal T n k π a) (i : Fin m) :
    (segmentInnerBlocks T n k π a i : Type (max uF uV)) →ₗ[ℂ]
      BlockTensor T (S₀ i) (D₀ i) :=
  let := T.topology
  let := T.generalLinearTopologicalGroup ((C₀).size i)
  let S := permutedShape (S₀ i) Fin.revPerm
  let D := permutedBlocks (T := T) (B := S₀ i) Fin.revPerm (D₀ i)
  let s := permutedParameter (B := S₀ i) Fin.revPerm (a i)
  let ev : (induced T S D s : Type (max uF uV)) →ₗ[ℂ] BlockTensor T S D :=
    Induction.FiniteProductTensorBijective.evalLinear (S.parabolic F.Carrier)
    _ (weylRepresentative (S₀ i) Fin.revPerm)
  let L : (segmentInnerBlocks T n k π a i : Type (max uF uV)) →ₗ[ℂ]
      (induced T S D s : Type (max uF uV)) := (A i).toLinearMap
  (PiTensorProduct.reindex ℂ (fun _ : Fin (k i + 1) => (π i : Type (max uF uV)))
    Fin.revPerm).symm.toLinearMap.comp (ev.comp L)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Regroup the local integral values in the source tensor. -/
def segmentReversalTensorValue (a : ∀ i, Fin (k i + 1) → ℂ)
    (A : SegmentLocalReversal T n k π a) :
    BlockTensor T C₀ (segmentInnerBlocks T n k π a) →ₗ[ℂ] BlockTensor T B₀ ρ₀ :=
  (segmentTensorRegroup T n k π).symm.toLinearMap.comp
    (PiTensorProduct.map (segmentReversalBlockValue T n k π a A))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 900000 in
omit [MeasurableSpace F.Carrier] in
theorem segmentReversalTensorValue_tprod (a : ∀ i, Fin (k i + 1) → ℂ)
    (A : SegmentLocalReversal T n k π a)
    (v : ∀ i : Fin (C₀).length, (segmentInnerBlocks T n k π a i : Type (max uF uV))) :
    segmentReversalTensorValue T n k π a A (PiTensorProduct.tprod ℂ v) =
      (segmentTensorRegroup T n k π).symm
        (PiTensorProduct.tprod ℂ (fun i : Fin (C₀).length =>
          segmentReversalBlockValue T n k π a A i (v i))) := by
  let C := segmentReversalBlockValue T n k π a A
  exact congrArg ((segmentTensorRegroup T n k π).symm : _ → _)
    (PiTensorProduct.map_tprod (R := ℂ) C v)

private abbrev segmentRadicalLevi (x : InversionCoordinates B₀ w → F.Carrier) :
    (C₀).Levi F.Carrier :=
  fun i => forwardRadicalPoint (S₀ i) Fin.revPerm
    (segmentInversionCoordinateFunctions (F := F) n k x i)

private theorem forwardRadicalPoint_eq_segmentRadicalLevi
    (x : InversionCoordinates B₀ w → F.Carrier) :
    forwardRadicalPoint B₀ w x = (C₀).leviEmbedding F.Carrier (segmentRadicalLevi n k x) := by
  refine (forwardRadicalPoint_segmentReversal n k x).trans
    (congrArg ((C₀).leviEmbedding F.Carrier) (funext fun i => ?_))
  refine congrArg (forwardRadicalPoint (S₀ i) Fin.revPerm) (funext fun q => ?_)
  let c := segmentInversionCoordinatesEquiv n k
  change x (c ⟨i, q⟩) =
    MeasurableEquiv.piCongrLeft (fun _ => F.Carrier) c.symm x ⟨i, q⟩
  simpa only [Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => F.Carrier) c.symm x
      (c ⟨i, q⟩)).symm

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3000000 in
private theorem hasIntegral_segmentReversal_tprod
    (μ : Measure F.Carrier) [SigmaFinite μ] (hF : letI := T.topology; BorelSpace F.Carrier)
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (hπ : letI := T.topology; ∀ i, (π i).IsAdmissible)
    (A : SegmentLocalReversal T n k π a)
    (hA : ∀ i : Fin m, IsIntertwiningIntegral (T := T) (B := S₀ i)
      μ Fin.revPerm (D₀ i) (a i) (A i))
    (v : ∀ i : Fin m, segmentInnerBlocks T n k π a i) :
    letI := T.topology
    letI := isTopologicalRing T
    SmoothWeakIntegral.HasIntegral
      (embeddedInducing T B₀ ρ₀ (segmentParametersWithOffsets k a t)).representation
      (Measure.pi fun _ : InversionCoordinates B₀ w => μ)
      (fun x => segmentTensorAtLevi T n k π a t (segmentRadicalLevi n k x)
        (PiTensorProduct.tprod ℂ v))
      (segmentReversalTensorValue T n k π a A (PiTensorProduct.tprod ℂ v)) := by
  let := T.topology
  let := isTopologicalRing T
  let r := segmentTensorRegroup T n k π
  let e := segmentInversionCoordinateFunctions (F := F) n k
  let fᵢ (i : Fin m) : X₀ i → BlockTensor T (S₀ i) (fun _ => π i) :=
    inversionCoordinateIntegrand (T := T) (B := S₀ i) (π := D₀ i) (s := a i)
      Fin.revPerm (v i) 1
  let vᵢ (i : Fin m) : BlockTensor T (S₀ i) (fun _ => π i) :=
    segmentReversalBlockValue T n k π a A i (v i)
  let τ (i : Fin m) : Representation ℂ ((S₀ i).leviSubgroup F.Carrier)
      (BlockTensor T (S₀ i) (D₀ i)) := (embeddedInducing T (S₀ i) (D₀ i) (a i)).representation
  have hᵢ (i : Fin m) :
      SmoothWeakIntegral.HasIntegral (τ i) (Measure.pi fun _ => μ) (fᵢ i) (vᵢ i) := by
    have h := hasIntegral_inversionCoordinates (T := T) (B := S₀ i) (π := D₀ i)
      (s := a i) (σ := Fin.revPerm) hF (hA i) (v i) 1
    rw [mul_one] at h
    exact h
  let φ (x : ∀ i : Fin m, X₀ i) :=
    r.symm (PiTensorProduct.tprod ℂ (fun i => fᵢ i (x i)))
  let Z : BlockTensor T B₀ ρ₀ := r.symm (PiTensorProduct.tprod ℂ vᵢ)
  let ρ := (embeddedInducing T B₀ ρ₀ (segmentParametersWithOffsets k a t)).representation
  have h := (SmoothWeakIntegral.hasIntegral_measurePreserving_equiv_iff (ρ := ρ) e
    (measurePreserving_segmentInversionCoordinateFunctions n k μ) φ Z).mp
      (hasIntegral_segmentTensor T n k π μ a t hπ fᵢ vᵢ hᵢ)
  have he (x : InversionCoordinates B₀ w → F.Carrier) :
      segmentTensorAtLevi T n k π a t (segmentRadicalLevi n k x)
        (PiTensorProduct.tprod ℂ v) =
      φ (e x) := by
    let b := segmentRadicalLevi n k x
    have hb (i : Fin m) :
        T.determinantNorm ((C₀).size i) (b i) = 1 :=
      determinantNorm_forwardRadicalPoint T (S₀ i) Fin.revPerm (e x i)
    have hc (i : Fin m) :
        inducedEval (B := S₀ i) (π := fun _ => π i) (s := a i) (v i) (b i) =
          fᵢ i (e x i) := by
      change inducedEval (v i) (b i) = inducedEval (v i) (b i * 1)
      rw [mul_one]
    exact (segmentTensorAtLevi_tprod T n k π a t b hb v).trans
      (congrArg (r.symm : _ → _) (congrArg (PiTensorProduct.tprod ℂ) (funext hc)))
  rw [← funext he] at h
  change SmoothWeakIntegral.HasIntegral ρ _
    (fun x => segmentTensorAtLevi T n k π a t (segmentRadicalLevi n k x)
      (PiTensorProduct.tprod ℂ v))
    (r.symm (PiTensorProduct.map (segmentReversalBlockValue T n k π a A)
      (PiTensorProduct.tprod ℂ v)))
  rw [PiTensorProduct.map_tprod]
  exact h

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
private theorem hasIntegral_segmentReversal
    (μ : Measure F.Carrier) [SigmaFinite μ] (hF : letI := T.topology; BorelSpace F.Carrier)
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (hπ : letI := T.topology; ∀ i, (π i).IsAdmissible)
    (A : SegmentLocalReversal T n k π a)
    (hA : ∀ i : Fin m, IsIntertwiningIntegral (T := T) (B := S₀ i)
      μ Fin.revPerm (D₀ i) (a i) (A i))
    (z : BlockTensor T C₀ (segmentInnerBlocks T n k π a)) :
    letI := T.topology
    letI := isTopologicalRing T
    SmoothWeakIntegral.HasIntegral
      (embeddedInducing T B₀ ρ₀ (segmentParametersWithOffsets k a t)).representation
      (Measure.pi fun _ : InversionCoordinates B₀ w => μ)
      (fun x => segmentTensorAtLevi T n k π a t (segmentRadicalLevi n k x) z)
      (segmentReversalTensorValue T n k π a A z) := by
  let := T.topology
  let := isTopologicalRing T
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    have hv := hasIntegral_segmentReversal_tprod T n k π μ hF a t hπ A hA v
    rw [map_smul]
    let L (x : InversionCoordinates B₀ w → F.Carrier) :=
      segmentTensorAtLevi T n k π a t (segmentRadicalLevi n k x)
    rw [show (fun x => L x (c • PiTensorProduct.tprod ℂ v)) =
      c • (fun x => L x (PiTensorProduct.tprod ℂ v)) from
      funext fun x => map_smul (L x) c _]
    exact hv.smul c
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add]
    let L (x : InversionCoordinates B₀ w → F.Carrier) :=
      segmentTensorAtLevi T n k π a t (segmentRadicalLevi n k x)
    rw [show (fun x => L x (z₁ + z₂)) = (fun x => L x z₁) + (fun x => L x z₂) from
      funext fun x => map_add (L x) z₁ z₂]
    exact h₁.add h₂

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 3000000 in
/-- Evaluate the ambient reversal integral by the local weak integrals. -/
theorem segmentReversal_integral_eval
    (μ : Measure F.Carrier) [SigmaFinite μ] (hF : letI := T.topology; BorelSpace F.Carrier)
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (hπ : letI := T.topology; ∀ i, (π i).IsAdmissible)
    (A : SegmentLocalReversal T n k π a)
    (hA : ∀ i : Fin m, IsIntertwiningIntegral (T := T) (B := S₀ i)
      μ Fin.revPerm (D₀ i) (a i) (A i))
    (P : InducedMap T B₀ ρ₀ (segmentParametersWithOffsets k a t)
      (B' := permutedShape B₀ w) (permutedBlocks (T := T) (B := B₀) w ρ₀)
      (permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t)))
    (hP : IsIntertwiningIntegral (T := T) (B := B₀)
      μ w ρ₀ (segmentParametersWithOffsets k a t) P)
    (f : induced T C₀ (segmentInnerBlocks T n k π a) t)
    (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier) :
    (PiTensorProduct.reindex ℂ (fun i => (ρ₀ i : Type (max uF uV))) w).symm
      (inducedEval (T := T) (B := permutedShape B₀ w)
        (π := permutedBlocks (T := T) (B := B₀) w ρ₀)
        (s := permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t))
        (P ((segmentInductionStages T n k π a t).symm f))
        (weylRepresentative B₀ w * g)) =
      segmentReversalTensorValue T n k π a A
        (inducedEval (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) f g) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let N := ∑ i, (k i + 1) * (n i + 1)
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let M := (B₀).leviSubgroup F.Carrier
  let : LocallyCompactSpace M := ((B₀).isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : NonarchimedeanGroup M :=
    Aubert.General.CorrectedFiltration.nonarchimedeanGroup_of_isInducing M.subtype
      Topology.IsInducing.subtypeVal
  let f₀ : induced T B₀ ρ₀ (segmentParametersWithOffsets k a t) :=
    (segmentInductionStages T n k π a t).symm f
  let z := inducedEval (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) f g
  have he (x : InversionCoordinates B₀ w → F.Carrier) :
      inversionCoordinateIntegrand (T := T) (B := B₀)
        (π := ρ₀) (s := segmentParametersWithOffsets k a t) w f₀ g x =
      segmentTensorAtLevi T n k π a t (segmentRadicalLevi n k x) z := by
    let b := segmentRadicalLevi n k x
    have hb (i : Fin m) : T.determinantNorm ((C₀).size i) (b i) = 1 :=
      determinantNorm_forwardRadicalPoint T (S₀ i) Fin.revPerm _
    change inducedEval (B := B₀) (π := ρ₀) (s := segmentParametersWithOffsets k a t)
      f₀ (forwardRadicalPoint B₀ w x * g) = _
    rw [forwardRadicalPoint_eq_segmentRadicalLevi n k x]
    exact (segmentInductionStages_symm_eval T n k π a t f
      ((C₀).leviEmbedding F.Carrier b * g)).trans (segmentTensorAtLevi_eval T n k π a t f b g hb)
  have h₁ := hasIntegral_inversionCoordinates (T := T) (B := B₀) (π := ρ₀)
    (s := segmentParametersWithOffsets k a t) (σ := w) hF hP f₀ g
  rw [funext he] at h₁
  have h₂ := hasIntegral_segmentReversal T n k π μ hF a t hπ A hA z
  let ρ := (embeddedInducing T B₀ ρ₀ (segmentParametersWithOffsets k a t)).representation
  exact SmoothWeakIntegral.HasIntegral.unique (ρ := ρ)
    (Aubert.General.compactOpenCofinal_of_nonarchimedean M)
    (embeddedInducing T B₀ ρ₀ (segmentParametersWithOffsets k a t)).isSmooth h₁ h₂

end Reversal

end Langlands.NormalizedIntertwining
