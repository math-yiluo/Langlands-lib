import Langlands.Endoscopy.CoTempered.MixedLabelTwist
import Langlands.Representation.Classification.SpehSegmentParameters

/-! # Centered strings of twists and the mixed Arthur plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Endoscopy.Classification Langlands.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence PadicField.TopologicalData _root_.Matrix
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n m : ℕ}

/-- Sum of the centered powers of the Artin norm, in descending order. -/
def artinStringTrace (k : ℕ) (w : weilSubgroup F E) : ℂ :=
  ∑ i : Fin k, (artinPower F E (((k : ℝ) - 1) / 2 - (i : ℕ)) w : ℂ)

theorem trace_twistL_artinPower (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (s : ℝ) (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace ((twistL (artinPower F E s) φ).val (w,b)).val =
      (artinPower F E s w : ℂ) * Matrix.trace (φ.val (w,b)).val := by
  change Matrix.trace (GeneralLinearGroup.scalar (Fin n) (artinPower F E s w) * φ.val (w,b)).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, trace_smul, smul_eq_mul]

variable (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- A centered trace string on a single segment has the Speh multisegment. -/
theorem artinLabel_string (h₀ : IsSupercuspidalCorrespondence _ c₀)
    (φ : LRep nonarchimedean (weilSubgroup F E) n) (hn : 0 < n)
    (ψ : LRep nonarchimedean (weilSubgroup F E) m) (k : ℕ)
    (ht : ∀ w b, Matrix.trace (ψ.val (w,b)).val = Matrix.trace (φ.val (w,b)).val * artinStringTrace k w)
    {Δ : (fieldData F E).Segment.{max u l,u}} (hφ : artinLabel c₀ φ = {Δ}) :
    artinLabel c₀ ψ = spehSegmentMultisegment Δ k := by
  let s (i : Fin k) := ((k : ℝ) - 1) / 2 - (i : ℕ)
  let X := fun i : Fin k => twistL (artinPower F E (s i)) φ
  have h (w : weilSubgroup F E) (b : SL₂) :
      Matrix.trace (ψ.val (w,b)).val = ∑ i, Matrix.trace ((X i).val (w,b)).val := by
    rw [ht, mul_comm, artinStringTrace, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (trace_twistL_artinPower φ (s i) w b).symm
  rw [artinLabel_sum c₀ ψ (d := fun _ : Fin k => n) X (fun _ => hn) h]
  simp only [X, artinLabel_twist c₀ h₀ hn, hφ, Multisegment.twist, Multiset.map_singleton]
  simpa only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn,
    Function.comp_apply] using! (Multiset.sum_map_singleton
      (List.ofFn (fun i : Fin k => Δ.twist (s i)) : Multiset (fieldData F E).Segment.{max u l,u}))

theorem artinStringTrace_two (w : weilSubgroup F E) :
    artinStringTrace 2 w = ((artinNorm F E).half w : ℂ) + ((artinNorm F E).half w : ℂ)⁻¹ := by
  unfold artinStringTrace
  rw [Fin.sum_univ_two]
  norm_num only [Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) / 2 - 1 = -(1 / 2) by ring]
  let ν := artinNorm F E
  change ((ν.norm w ^ (1 / 2 : ℝ) : ℝ) : ℂ) + ((ν.norm w ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) =
    (Real.sqrt (ν.norm w) : ℂ) + (Real.sqrt (ν.norm w) : ℂ)⁻¹
  rw [Real.rpow_neg (ν.positive w).le, Complex.ofReal_inv, Real.sqrt_eq_rpow]

/-- Substitute the Artin diagonal into the Arthur factor in the shape identity. -/
theorem Shape.trace_associated {A : ARep nonarchimedean (weilSubgroup F E) m} (x : Shape A)
    (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace ((associatedArtinRep A).val (w,b)).val =
      Matrix.trace ((associatedArtinRep x.base).val (w,b)).val * artinStringTrace 2 w := by
  let ν := artinNorm F E
  change Matrix.trace (A.val ((w,b),ν.diagonal w)).val = _
  rw [x.trace,artinStringTrace_two]
  apply congrArg (fun z => Matrix.trace (x.base.val ((w,b),ν.diagonal w)).val * z)
  change Matrix.trace (ν.diagonal w).val = _
  have h : (ν.diagonal w).val = !![(ν.half w : ℂ), 0; 0, (ν.half w : ℂ)⁻¹] :=
    Matrix.SpecialLinearGroup.diag2_coe' (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (ν.positive w)).ne')
  rw [h, Matrix.trace, Fin.sum_univ_two]
  rfl

/-- The actual source label of the mixed row from the segment of its base. -/
theorem Shape.rowLabel_source (h₀ : IsSupercuspidalCorrespondence _ c₀)
    {A : ARep nonarchimedean (weilSubgroup F E) m} (x : Shape A)
    {Δ : (fieldData F E).Segment.{max u l,u}} (hb : rowLabel c₀ x.base = {Δ}) :
    rowLabel c₀ A = spehSegmentMultisegment Δ 2 :=
  artinLabel_string c₀ h₀ _ x.pos _ 2 x.trace_associated hb

end Langlands.Endoscopy.CoTempered.MixedOperators
