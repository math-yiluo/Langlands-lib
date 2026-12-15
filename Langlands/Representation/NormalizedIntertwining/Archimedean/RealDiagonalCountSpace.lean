import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountTransfer

/-! # The subspace of fixed exterior counts -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear
open LeviTensor JacquetTranslation TranslationFrame Module
open private translationTensorMatrix from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule
open scoped Matrix Matrix.Norms.Operator _root_.Topology

variable {N : ℕ} (B : BlockShape N) (i : Fin B.length) {d m : ℕ}
local notation "I" => TranslationTensorIndex N d m
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem entries_enum (S : TranslationSubset N d) :
    (S.val.filter fun x => B.coordinateBlock x = i).card =
      ∑ j, if B.coordinateBlock (enum S j) = i then 1 else 0 := by
  rw [sum_enum S (fun x => if B.coordinateBlock x = i then 1 else 0)]
  simp

private theorem entries_minor (A : Mat)
    (hA : ∀ x y, A x y ≠ 0 → B.coordinateBlock x = B.coordinateBlock y)
    (S T : TranslationSubset N d) (h : minorMat A S T ≠ 0) :
    (S.val.filter fun x => B.coordinateBlock x = i).card =
      (T.val.filter fun x => B.coordinateBlock x = i).card := by
  rw [minorMat_apply,Matrix.det_apply] at h
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [entries_enum,entries_enum,← Equiv.sum_comp σ (fun j => if B.coordinateBlock (enum S j) = i then 1 else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : A (enum S (σ j)) (enum T j) ≠ 0 := by
    intro he
    apply hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by exact he),smul_zero]
  rw [hA _ _ hj]

/-- Two independent counts of the ordinary and dual entries at a block. -/
def realDiagonalCounts (x : I) : ℕ × ℕ :=
  (realDiagonalEntries B i (Prod.fst ∘ x), realDiagonalEntries B i (Prod.snd ∘ x))

theorem realDiagonalCounts_eq (g : Langlands.GeneralLinear N ℂ)
    (hg : ∀ x y, g x y ≠ 0 → B.coordinateBlock x = B.coordinateBlock y)
    (hg' : ∀ x y, (g⁻¹) x y ≠ 0 → B.coordinateBlock x = B.coordinateBlock y)
    (x y : I) (h : (translationTensorBasis N d m).repr
      (translationTensorRep N d m g (translationTensorBasis N d m x)) y ≠ 0) :
    realDiagonalCounts B i y = realDiagonalCounts B i x := by
  rw [translationTensorMatrix] at h
  have hj (j : Fin m) := mul_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j))
  exact Prod.ext (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = _) fun j _ => entries_minor B i g.val hg (y j).1 (x j).1 (hj j).1)
    (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = _) fun j _ => (entries_minor B i (g⁻¹).val hg' (x j).2 (y j).2 (hj j).2).symm)

variable (u : TranslationFrame N) (d m : ℕ) (c : ℕ × ℕ)

/-- The span in the ambient frame of the basis vectors with the prescribed counts. -/
def realDiagonalCountSpace : Submodule ℂ (TranslationTensorIndex N d m → ℂ) :=
  Submodule.span ℂ (realDiagonalBasis u d m '' {x | realDiagonalCounts B i x = c})

local notation "W" => realDiagonalCountSpace B i u d m c

theorem realDiagonalCountSpace_mem (x : TranslationTensorIndex N d m) :
    realDiagonalBasis u d m x ∈ W ↔ realDiagonalCounts B i x = c :=
  Basis.self_mem_span_image _

theorem realDiagonalCountSpace_complex (g : Langlands.GeneralLinear N ℂ)
    (hg : ∀ x y, g x y ≠ 0 → B.coordinateBlock x = B.coordinateBlock y)
    (hg' : ∀ x y, (g⁻¹) x y ≠ 0 → B.coordinateBlock x = B.coordinateBlock y) :
    ∀ y ∈ W, u.chart d m (translationTensorRep N d m g ((u.chart d m).symm y)) ∈ W := by
  let f := (u.chart d m).toLinearMap.comp ((translationTensorRep N d m g).comp (u.chart d m).symm.toLinearMap)
  suffices W ≤ (W).comap f from fun _ hy => this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  apply (realDiagonalBasis u d m).mem_span_image.mpr
  intro y hy
  have h := Finsupp.mem_support_iff.mp hy
  simp only [f,realDiagonalBasis,Basis.map_repr,Basis.map_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
  exact (realDiagonalCounts_eq B i g hg hg' x y h).trans hx

private theorem levi_nonzero (g : B.Levi ℝ) (x y : Fin N)
    (h : complexMatrix (B.leviEmbedding ℝ g) x y ≠ 0) : B.coordinateBlock x = B.coordinateBlock y := by
  obtain ⟨⟨a,v⟩,rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨b,w⟩,rfl⟩ := B.indexEquiv.surjective y
  change B.coordinateBlock (B.index a v) = B.coordinateBlock (B.index b w)
  rw [coordinateBlock_index,coordinateBlock_index]
  exact Classical.byContradiction fun hab => h (by
    erw [complexMatrix_apply,B.leviEmbedding_apply_ne ℝ g v w hab,Complex.ofReal_zero])

/-- Every element of the real Levi preserves both counts. -/
def RealDiagonalCountSpaceStatement : Prop :=
  ∀ g : B.Levi ℝ, ∀ y ∈ W, u.action d m (B.leviEmbedding ℝ g) y ∈ W

theorem realDiagonalCountSpace_action : RealDiagonalCountSpaceStatement B i u d m c := by
  intro g y hy
  have h := realDiagonalCountSpace_complex B i u d m c _ (levi_nonzero B g)
    (by rw [complexMatrix_inv,← map_inv]; exact levi_nonzero B _) y hy
  rwa [← action_chart, LinearEquiv.apply_symm_apply] at h

theorem realDiagonalCountSpace_derivative
    (Z : ∀ j, Matrix (Fin (B.size j)) (Fin (B.size j)) ℝ) (y) (hy : y ∈ W) :
    u.derivative d m (blockLieMatrix B Z) y ∈ W := by
  apply (W).closed_of_finiteDimensional.mem_of_tendsto (u.slope d m (blockLieMatrix B Z) y)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [expCurve_blockLieMatrix]
  exact (W).smul_mem _ ((W).sub_mem (realDiagonalCountSpace_action B i u d m c _ y hy) hy)

#check RealDiagonalCountSpaceStatement
end Langlands.NormalizedIntertwining.Archimedean
