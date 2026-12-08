import Langlands.Representation.NormalizedIntertwining.Archimedean.ParabolicIwasawa
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylGeometry

/-! # Haar measure of `GL_N(F)` in Iwasawa coordinates of a Weyl-conjugated parabolic -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean Langlands.GroupScheme.GeneralLinear
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelMeasurable''' {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) :=
  borel _
local instance glBorelSpace''' {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitsBorelMeasurable''' : MeasurableSpace (Fˣ) := borel _
local instance unitsBorelSpace''' : BorelSpace (Fˣ) := ⟨rfl⟩
local instance unitsSecondCountable''' : SecondCountableTopology (Fˣ) :=
  (show Topology.IsEmbedding (Units.val : Fˣ → F) from
    Units.isEmbedding_val₀).isInducing.secondCountableTopology
local instance matrixSecondCountable''' {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance matrixLocallyCompact''' {n : ℕ} : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
local instance glSecondCountable''' {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance glLocallyCompact''' {n : ℕ} : LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace
local instance compactSpace''' {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' n)
local instance compactSecondCountable''' {n : ℕ} : SecondCountableTopology (unitaryCompact F n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable {N : ℕ}

/-- Conjugation by an element of `K` preserves the Haar probability measure on `K`. -/
theorem lintegral_compactHaar_conj (w : Langlands.GeneralLinear N F) (hw : w ∈ unitaryCompact F N)
    (φ : Langlands.GeneralLinear N F → ℝ≥0∞) :
    ∫⁻ k, φ (w⁻¹ * k.val * w) ∂(compactHaar N) = ∫⁻ k, φ k.val ∂(compactHaar N) := by
  let kw : unitaryCompact F N := ⟨w, hw⟩
  have h1 := lintegral_mul_right_eq_self (μ := compactHaar (F := F) N)
    (fun k => φ (w⁻¹ * k.val)) kw
  have h2 := lintegral_mul_left_eq_self (μ := compactHaar (F := F) N) (fun k => φ k.val) kw⁻¹
  calc ∫⁻ k, φ (w⁻¹ * k.val * w) ∂(compactHaar N)
      = ∫⁻ k, φ (w⁻¹ * k.val) ∂(compactHaar N) := by
        refine Eq.trans ?_ h1
        refine lintegral_congr fun k => ?_
        simp only [mul_assoc]
        rfl
    _ = ∫⁻ k, φ k.val ∂(compactHaar N) := h2

variable [MeasurableSpace F] [BorelSpace F]

/-- **Iwasawa coordinates of the Weyl-conjugated parabolic.** If a Haar measure `μG` is right
invariant and satisfies the parabolic Iwasawa formula with the constant `c` for every block
shape, then `∫_G f = c ∫_M ∫_{U'} ∫_K f(m w⁻¹ u' w k)` with `u'` in the radical of the permuted
shape `σB` and `w = w_σ`. -/
theorem lintegral_weyl_parabolic (μG : Measure (Langlands.GeneralLinear N F)) [μG.IsHaarMeasure]
    [μG.IsMulRightInvariant] (μT : Measure Fˣ) [μT.IsHaarMeasure] [SigmaFinite μT]
    (μ : Measure F) [μ.IsAddHaarMeasure] (c : ℝ≥0)
    (hc : ∀ (A : BlockShape N) (f : Langlands.GeneralLinear N F → ℝ≥0∞), Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ m, ∫⁻ u, ∫⁻ k,
        f (A.leviEmbedding F m * scalarRadicalPattern A (fun _ => True) u * k.val)
        ∂(compactHaar N) ∂(Measure.pi fun _ : A.RadicalPatternEntries (fun _ => True) => μ)
        ∂(Measure.pi fun i => borelHaar μT μ (A.size i)))
    (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (f : Langlands.GeneralLinear N F → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂μG = c * ∫⁻ m, ∫⁻ u, ∫⁻ k,
      f (B.leviEmbedding F m * ((weylRepresentative F B σ)⁻¹ *
        scalarRadicalPattern (permutedShape B σ) (fun _ => True) u * weylRepresentative F B σ) *
          k.val)
      ∂(compactHaar N)
      ∂(Measure.pi fun _ : (permutedShape B σ).RadicalPatternEntries (fun _ => True) => μ)
      ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) := by
  set w := weylRepresentative F B σ with hw_def
  have hw : w ∈ unitaryCompact F N := weylRepresentative_mem_unitaryCompact B σ
  let A' := permutedShape B σ
  -- conjugation invariance of `μG`
  have hconjG : ∫⁻ g, f g ∂μG = ∫⁻ g, f (w⁻¹ * g * w) ∂μG := by
    rw [← lintegral_mul_right_eq_self f w,
      ← lintegral_mul_left_eq_self (fun g => f (g * w)) w⁻¹]
  have hf' : Measurable fun g => f (w⁻¹ * g * w) :=
    hf.comp ((measurable_const_mul _).mul_const _)
  rw [hconjG, hc A' _ hf']
  have hK : ∀ X : Langlands.GeneralLinear N F,
      ∫⁻ k, f (w⁻¹ * (X * k.val) * w) ∂(compactHaar N) =
        ∫⁻ k, f (w⁻¹ * X * w * k.val) ∂(compactHaar N) := by
    intro X
    rw [← lintegral_compactHaar_conj w hw (fun y => f (w⁻¹ * X * w * y))]
    refine lintegral_congr fun k => ?_
    congr 1
    group
  simp only [hK]
  have hM' : ∀ H : A'.Levi F → ℝ≥0∞,
      ∫⁻ m', H m' ∂(Measure.pi fun i => borelHaar μT μ (A'.size i)) =
        ∫⁻ m, H (fun i => m (σ⁻¹ i)) ∂(Measure.pi fun i => borelHaar μT μ (B.size i)) := by
    intro H
    have hmp := measurePreserving_piCongrLeft
      (fun j : Fin B.length => borelHaar μT μ (B.size j)) (σ⁻¹ : Equiv.Perm (Fin B.length))
    exact ((hmp.symm _).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) H).symm
  rw [hM' (fun m' => ∫⁻ u, ∫⁻ k, f (w⁻¹ * (A'.leviEmbedding F m' *
      scalarRadicalPattern A' (fun _ => True) u) * w * k.val) ∂(compactHaar N)
      ∂(Measure.pi fun _ : A'.RadicalPatternEntries (fun _ => True) => μ))]
  have hpt : ∀ (m : B.Levi F) (u : A'.RadicalPatternEntries (fun _ => True) → F),
      w⁻¹ * (A'.leviEmbedding F (fun i => m (σ⁻¹ i)) * scalarRadicalPattern A' (fun _ => True) u) *
        w = B.leviEmbedding F m * (w⁻¹ * scalarRadicalPattern A' (fun _ => True) u * w) := by
    intro m u
    rw [← weylRepresentative_conj_leviEmbedding B σ m, ← hw_def]
    group
  simp only [hpt]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
