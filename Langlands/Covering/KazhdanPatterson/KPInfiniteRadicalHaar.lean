import Langlands.Covering.KazhdanPatterson.KPInfiniteRectangularModulus
import Langlands.Global.AdelesSecondCountable
import Langlands.Group.GL.BlockUnipotentHaarProof

/-! # Haar measure and the Levi action on the infinite block radical -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal
open MeasureTheory MeasureTheory.Measure NumberField

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicBlockDeterminantCharacter
open Langlands.HarmonicAnalysis

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "R" => InfiniteAdeles K
local notation "U" => B.unipotentRadical (InfiniteAdeles K)
local notation "V" => B.RadicalCoordinates (InfiniteAdeles K)
local notation "M" => B.Levi (InfiniteAdeles K)

private local instance : SecondCountableTopology (InfiniteAdeles K) :=
  infiniteAdeles_secondCountableTopology K
private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) R) := borel _
private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) R) := ⟨rfl⟩
private local instance (a b : ℕ) : SecondCountableTopology (Matrix (Fin a) (Fin b) R) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → R))
private local instance (a b : ℕ) : LocallyCompactSpace (Matrix (Fin a) (Fin b) R) :=
  inferInstanceAs (LocallyCompactSpace (Fin a → Fin b → R))

private abbrev rectangle (ij : B.UpperPair) := Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) R
private abbrev blockHaar (ij : B.UpperPair) : Measure (rectangle K B ij) := addHaar
private local instance : BorelSpace V := Pi.borelSpace

variable [MeasurableSpace (B.unipotentRadical (InfiniteAdeles K))]
  [BorelSpace (B.unipotentRadical (InfiniteAdeles K))]

/-- Product of additive Haar measures on the strictly upper blocks,
transported to the unipotent radical. -/
def kpInfiniteRadicalHaar : Measure U :=
  (Measure.pi (blockHaar K B)).map (B.radicalCoordinatesHomeomorph R).symm

theorem kpInfiniteRadicalHaar_isHaarMeasure : (kpInfiniteRadicalHaar K B).IsHaarMeasure :=
  B.coordinateHaar_of_triangular R finiteTriangularTranslation (blockHaar K B)

omit [NumberField K] [MeasurableSpace U] [BorelSpace U] in
private theorem rightCorrection (u : U) (ij : B.UpperPair) (X Y : V)
    (h : ∀ kl : B.UpperPair, kl.1.2.val - kl.1.1.val < ij.1.2.val - ij.1.1.val → X kl = Y kl) :
    (B.radicalCoordinates R ((B.radicalCoordinates R).symm X * u) - X) ij =
      (B.radicalCoordinates R ((B.radicalCoordinates R).symm Y * u) - Y) ij := by
  simp only [Pi.sub_apply, B.radicalCoordinates_mul R, Equiv.apply_symm_apply]
  have he :
      (∑ k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2},
        X ⟨(ij.1.1, k), k.2.1⟩ * B.radicalCoordinates R u ⟨(k, ij.1.2), k.2.2⟩) =
      (∑ k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2},
        Y ⟨(ij.1.1, k), k.2.1⟩ * B.radicalCoordinates R u ⟨(k, ij.1.2), k.2.2⟩ :
          rectangle K B ij) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h ⟨(ij.1.1, k), k.2.1⟩]
    have hi : ij.1.1.val < k.val.val := k.2.1
    have hj : k.val.val < ij.1.2.val := k.2.2
    dsimp
    omega
  rw [he]
  abel

/-- Right multiplication is triangular with respect to the block differences. -/
theorem kpInfiniteRadicalHaar_isMulRightInvariant :
    (kpInfiniteRadicalHaar K B).IsMulRightInvariant := by
  constructor
  intro u
  let e := B.radicalCoordinatesHomeomorph R
  let f : V → V := fun X => B.radicalCoordinates R ((B.radicalCoordinates R).symm X * u) - X
  have hf : Continuous f :=
    ((B.continuous_radicalCoordinates R).comp
      ((B.continuous_radicalCoordinates_symm R).mul continuous_const)).sub continuous_id
  have hp := finiteTriangularTranslation B.UpperPair (rectangle K B) (blockHaar K B)
    (fun ij => ij.1.2.val - ij.1.1.val) f hf.measurable (rightCorrection K B u)
  have he : (fun x : U => x * u) ∘ e.symm = e.symm ∘ (fun X ij => f X ij + X ij) := by
    funext X
    apply e.injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    funext ij
    exact (sub_add_cancel _ _).symm
  change ((Measure.pi (blockHaar K B)).map e.symm).map (fun x : U => x * u) =
    (Measure.pi (blockHaar K B)).map e.symm
  rw [Measure.map_map (measurable_mul_const u) e.symm.measurable, he,
    ← Measure.map_map e.symm.measurable hp.measurable, hp.map_eq]

private def factor (m : M) (ij : Fin B.length × Fin B.length) : ℝ≥0 :=
  (infiniteDeterminantNorm K (B.size ij.1) (m ij.1) : ℝ≥0) ^ B.size ij.2 /
    (infiniteDeterminantNorm K (B.size ij.2) (m ij.2) : ℝ≥0) ^ B.size ij.1

omit [MeasurableSpace U] [BorelSpace U] in
private theorem prod_factor (m : M) : (∏ ij : B.UpperPair, factor K B m ij.val) =
    (infiniteLeviCharacter K B m : ℝ≥0) := by
  rw [infiniteLeviCharacter_apply]
  simp only [Units.coe_prod, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  change (∏ ij : B.UpperPair, factor K B m ij.val) =
    ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), factor K B m (i,j)
  rw [← Finset.prod_subtype (Finset.univ.filter (fun ij : Fin B.length × Fin B.length =>
    ij.1 < ij.2)) (by simp) (factor K B m)]
  simp only [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]

/-- Conjugation by a block diagonal matrix pushes the radical measure forward
by the reciprocal of the pairwise determinant character. -/
theorem kpInfiniteRadicalHaar_map (m : M) :
    (kpInfiniteRadicalHaar K B).map (B.leviAction R m) =
      (infiniteLeviCharacter K B m : ℝ≥0)⁻¹ • kpInfiniteRadicalHaar K B := by
  let ν := blockHaar K B
  let f : (ij : B.UpperPair) → rectangle K B ij → rectangle K B ij := fun ij X =>
    (m ij.1.1).val * X * ((m ij.1.2)⁻¹).val
  have hf (ij : B.UpperPair) : Measurable (f ij) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hs (ij : B.UpperPair) : (ν ij).map (f ij) = (factor K B m ij.val)⁻¹ • ν ij := by
    unfold factor
    simpa only [map_inv, Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv] using
      kpInfiniteRectangular_map K (ν ij) (m ij.1.1) (m ij.1.2)⁻¹
  let : ∀ ij, SigmaFinite ((ν ij).map (f ij)) := fun ij => by rw [hs]; infer_instance
  have hprod : (Measure.pi ν).map (fun X ij => f ij (X ij)) =
      (infiniteLeviCharacter K B m : ℝ≥0)⁻¹ • Measure.pi ν := by
    rw [Measure.pi_map_pi (fun ij => (hf ij).aemeasurable)]
    simp_rw [hs]
    rw [pi_nnreal_smul, Finset.prod_inv_distrib, prod_factor]
  let e := B.radicalCoordinatesHomeomorph R
  have ha : Measurable (B.leviAction R m) :=
    ((B.continuous_leviAction R).comp (continuous_const.prodMk continuous_id)).measurable
  have hcoord : (B.leviAction R m) ∘ e.symm = e.symm ∘ (fun X ij => f ij (X ij)) := by
    funext X
    apply e.injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    funext ij
    exact B.radicalCoordinates_leviAction_symm R m X ij
  have hF : Measurable (fun (X : V) ij => f ij (X ij)) :=
    measurable_pi_iff.mpr (fun ij => (hf ij).comp (measurable_pi_apply ij))
  change ((Measure.pi ν).map e.symm).map _ = _
  rw [Measure.map_map ha e.symm.measurable, hcoord,
    ← Measure.map_map e.symm.measurable hF, hprod, Measure.map_smul _ e.symm.measurable.aemeasurable]
  rfl

end Langlands.KazhdanPatterson
