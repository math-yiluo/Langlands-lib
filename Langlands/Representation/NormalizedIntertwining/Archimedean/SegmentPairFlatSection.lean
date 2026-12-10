import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentCompactExponentShiftProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentWeightCalculus
import Langlands.Representation.NormalizedIntertwining.Archimedean.CharacterPairOpenCell

/-!
# Flat sections in the two-block determinant integral

At center parameters `(0, -u)`, the flat section is jointly smooth in the
parameter and the matrix variable, is entire at each fixed matrix, and has
the determinant covariance required for the open-cell integral.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.GodementJacquet
open Langlands.HarmonicAnalysis Langlands.RankinSelberg
open Langlands.Global.CuspidalPairEisenstein
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {K : Type} [RCLike K] {r t : ℕ}

local notation "B" => blockShape r t
local notation "G" => GeneralLinear (r + t + 2) K
local notation "T" => Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K
local notation "S" => Matrix (Fin ((r + 1) + (t + 1))) (Fin ((r + 1) + (t + 1))) K
local notation "e" => GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)

/-- The two center parameters with difference `u` and first parameter zero. -/
def zeroFirstCenter (u : ℂ) : Fin 2 → ℂ := ![0, -u]

/-- A flat induced section with the first center parameter held at zero. -/
def segmentPairFlatValue (π : Blocks K B) (f : inducedKFinite π 0) (u : ℂ) (g : G) : ℂ :=
  (changeExponents B π 0 (zeroFirstCenter u) f).val g

private theorem flatValue_eq (π : Blocks K B) (f : inducedKFinite π 0) (u : ℂ) (g : G) :
    segmentPairFlatValue π f u g =
      Complex.exp (-u * (blockLogWeight B (1 : Fin 2) g : ℂ)) * f.val g := by
  have h := congrFun (changeExponents_coe π 0 (zeroFirstCenter u) f) g
  simp only [sub_zero, exponentWeight_eq_blockFlatWeight] at h
  change segmentPairFlatValue π f u g = Complex.exp
    (∑ i : Fin 2, zeroFirstCenter u i * (blockLogWeight B i g : ℂ)) * f.val g at h
  simpa only [Fin.sum_univ_two, zeroFirstCenter, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, zero_add] using h

open scoped Matrix.Norms.Operator in
private theorem blockLogWeight_contDiffOn :
    ContDiffOn ℝ ∞ (unitsExtension (fun g : G => (blockLogWeight B (1 : Fin 2) g : ℂ)))
      {M : T | IsUnit M} :=
  contDiffOn_unitsExtension
    (Complex.ofRealCLM.contDiff.comp_contMDiff (smooth_blockLogWeight B (1 : Fin 2)))

set_option maxHeartbeats 1300000 in
private theorem flatValue_contDiffOn (π : Blocks K B) (f : inducedKFinite π 0) :
    ContDiffOn ℝ ∞ (fun z : ℂ × S =>
      unitsExtension (fun M => segmentPairFlatValue π f z.1 ((e).symm M)) z.2)
      (univ ×ˢ {M | IsUnit M}) := by
  let instT : NormedAddCommGroup T := Matrix.linftyOpNormedAddCommGroup
  let instST : SeminormedAddCommGroup T := Matrix.linftyOpSeminormedAddCommGroup
  let instSpaceT : NormedSpace ℝ T := Matrix.linftyOpNormedSpace
  let R : S →ₗ[ℝ] T :=
    (Matrix.reindexLinearEquiv ℝ K (twoBlockRowIndex r t).symm (twoBlockRowIndex r t).symm).toLinearMap
  have hR : ContDiff ℝ ∞ R := R.toContinuousLinearMap.contDiff
  have hRu : MapsTo R {M : S | IsUnit M} {M : T | IsUnit M} := by
    rintro M ⟨M, rfl⟩
    exact ((e).symm M).isUnit
  have hf := (contDiffOn_unitsExtension f.2.1.1).comp hR.contDiffOn hRu
  have hL := (blockLogWeight_contDiffOn (K := K) (r := r) (t := t)).comp hR.contDiffOn hRu
  have hs : MapsTo Prod.snd ((univ : Set ℂ) ×ˢ {M : S | IsUnit M}) {M : S | IsUnit M} :=
    fun _ h => h.2
  have hu : ContDiff ℝ ∞ (fun z : ℂ × S => -z.1) := contDiff_fst.neg
  have hexp : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp (n := ∞)).restrict_scalars (𝕜' := ℂ) ℝ
  refine ((hexp.comp_contDiffOn (hu.contDiffOn.mul
    (hL.comp contDiff_snd.contDiffOn hs))).mul (hf.comp contDiff_snd.contDiffOn hs)).congr ?_
  rintro ⟨u, M⟩ ⟨_, ⟨M, rfl⟩⟩
  change unitsExtension (fun M' => segmentPairFlatValue π f u ((e).symm M')) M.val =
    Complex.exp (-u * unitsExtension (fun g : G => (blockLogWeight B (1 : Fin 2) g : ℂ))
      (((e).symm M).val)) * unitsExtension f.val (((e).symm M).val)
  simpa only [unitsExtension_val] using flatValue_eq π f u ((e).symm M)

private theorem flatValue_differentiable (π : Blocks K B) (f : inducedKFinite π 0) (g : G) :
    Differentiable ℂ (fun u => segmentPairFlatValue π f u g) := by
  simp only [flatValue_eq]
  exact (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _)).mul_const _

private theorem halfExponents (r t : ℕ) :
    ((blockHalfExponent (blockShape r t).size (0 : Fin 2) : ℝ) : ℂ) = ((t : ℂ) + 1) / 2 ∧
    ((blockHalfExponent (blockShape r t).size (1 : Fin 2) : ℝ) : ℂ) = -(((r : ℂ) + 1) / 2) := by
  let sz : Fin 2 → ℕ := (blockShape r t).size
  change ((blockHalfExponent sz 0 : ℝ) : ℂ) = ((t : ℂ) + 1) / 2 ∧
    ((blockHalfExponent sz 1 : ℝ) : ℂ) = -(((r : ℂ) + 1) / 2)
  have h₀ : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
  have h₁ : Finset.univ.filter (fun j : Fin 2 => j < (1 : Fin 2)) = {0} := by decide
  have h₂ : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
  have h₃ : Finset.univ.filter (fun j : Fin 2 => j < (0 : Fin 2)) = ∅ := by decide
  constructor
  · rw [blockHalfExponent, h₀, h₃, Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero, sub_zero]
    change (((((t + 1 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) = _
    push_cast
    rfl
  · rw [blockHalfExponent, h₂, h₁, Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero, zero_sub]
    change (((-((r + 1 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) = _
    push_cast
    ring

/-- The two determinant characters on the ordered Levi blocks. -/
def twoBlockDeterminantCharacters (p q : Kˣ →* ℂˣ)
    (i : Fin 2) : GeneralLinear ((B).size i) K →* ℂˣ :=
  (if i = 0 then p else q).comp determinant

set_option maxHeartbeats 1000000 in
private theorem flatValue_covariance (p q : Kˣ →* ℂˣ) (π : Blocks K B)
    (hχ : ∀ i (v : (π i).KFinite) g,
      v.val g = (twoBlockDeterminantCharacters (r := r) (t := t) p q i g : ℂ) * v.val 1)
    (f : inducedKFinite π 0) (u : ℂ) (b : (B).parabolic K) (g : G) :
    segmentPairFlatValue π f u (b.val * g) =
      (twistUnitCharacter p (((t : ℂ) + 1) / 2)
        (determinant ((B).leviProjection K b (0 : Fin 2))) : ℂ) *
        (twistUnitCharacter q (-u - ((r : ℂ) + 1) / 2)
          (determinant ((B).leviProjection K b (1 : Fin 2))) : ℂ) * segmentPairFlatValue π f u g := by
  let m := (B).leviProjection K b
  let f' := changeExponents B π 0 (zeroFirstCenter u) f
  have hb : b.val = ((B).unipotentPart K b).1.val * (B).leviEmbedding K m :=
    congrArg Subtype.val (((B).decomposition K).symm_apply_apply b).symm
  have hu : ((B).unipotentPart K b).1.val ∈ (B).unipotentSubgroup K :=
    ⟨((B).unipotentPart K b).1, ((B).unipotentPart K b).2, rfl⟩
  have hcov : f'.val ∈ covariantFunctions π (zeroFirstCenter u) := f'.2.1.2 []
  change f'.val (b.val * g) = _ * _ * f'.val g
  rw [hb, mul_assoc, hcov.1 _ hu, inducedKFinite_character_covariance _ hχ]
  suffices h : characterInducingMultiplier (twoBlockDeterminantCharacters p q) (zeroFirstCenter u) m =
      (twistUnitCharacter p (((t : ℂ) + 1) / 2) (determinant (m (0 : Fin 2))) : ℂ) *
        (twistUnitCharacter q (-u - ((r : ℂ) + 1) / 2) (determinant (m (1 : Fin 2))) : ℂ) by
    rw [h]
  obtain ⟨h₀, h₁⟩ := halfExponents r t
  change (∏ i : Fin 2, (↑↑↑(normalizedDeterminantAbs K ((B).size i) (m i)) : ℂ) ^
    (zeroFirstCenter u i + (blockHalfExponent (B).size i : ℂ))) *
      (∏ i : Fin 2, (twoBlockDeterminantCharacters p q i (m i) : ℂ)) = _
  have hn : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.prod_univ_two, h₀, h₁, zeroFirstCenter, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, twoBlockDeterminantCharacters, ite_true,
    hn, ite_false, MonoidHom.comp_apply, twistUnitCharacter_apply,
    normalizedDeterminantAbs, sub_eq_add_neg]
  ring

/-- The boundary continuation applies to flat sections induced from two determinant characters. -/
def SegmentPairFlatSectionFor (K : Type) [RCLike K] [MeasurableSpace K] : Prop :=
  ∀ (r t : ℕ) (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ),
    SegmentPairOpenCellContinuationFor r t p q shift D →
    t ≤ r → ∀ (π : Blocks K (blockShape r t)),
      (∀ i (v : (π i).KFinite) g, v.val g =
        (twoBlockDeterminantCharacters (r := r) (t := t) p q i g : ℂ) * v.val 1) →
      ∀ (ρ : Measure (Matrix (Fin (t + 1)) (Fin (r + 1)) K)) [ρ.IsAddHaarMeasure] [SFinite ρ]
        (g : GeneralLinear (r + t + 2) K) (f : inducedKFinite π 0),
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
        ∀ u, 0 < (segmentPairDeterminantExponent r t (u + shift)).re →
          Integrable (fun X => segmentPairFlatValue π f u
            (openCellWeyl K r t * openCellUnipotent K r t X * g)) ρ ∧
          H u = segmentPairRegularizer D r t u *
            ∫ X, segmentPairFlatValue π f u
              (openCellWeyl K r t * openCellUnipotent K r t X * g) ∂ρ

theorem segmentPairFlatSection [MeasurableSpace K] : SegmentPairFlatSectionFor K := by
  intro r t p q shift D hcont hrt π hχ ρ hρ hρs g f
  exact hcont hrt ρ g (segmentPairFlatValue π f) (flatValue_contDiffOn π f)
    (flatValue_differentiable π f) (flatValue_covariance p q π hχ f)

variable (r t) in
/-- The product-measure continuation applies to flat sections in either block order. -/
theorem segmentPairProductFlatSection [MeasurableSpace K]
    (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ)
    (hcont : SegmentPairProductOpenCellFor r t p q shift D)
    (π : Blocks K B) (hχ : ∀ i (v : (π i).KFinite) g,
      v.val g = (twoBlockDeterminantCharacters p q i g : ℂ) * v.val 1)
    (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure] (g : G) (f : inducedKFinite π 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ u, 0 < (segmentPairDeterminantExponent r t (u + shift)).re →
        Integrable (fun X => segmentPairFlatValue π f u
          (openCellWeyl K r t * openCellUnipotent K r t X * g))
          (rectangularMeasure μ (t + 1) (r + 1)) ∧
        H u = segmentPairRegularizer D r t u *
          ∫ X, segmentPairFlatValue π f u (openCellWeyl K r t * openCellUnipotent K r t X * g)
            ∂(rectangularMeasure μ (t + 1) (r + 1)) :=
  hcont μ g (segmentPairFlatValue π f) (flatValue_contDiffOn π f)
    (flatValue_differentiable π f) (flatValue_covariance p q π hχ f)

end Langlands.NormalizedIntertwining.Archimedean
