import Langlands.Group.GL.BlockUnipotentHaarProof
import Langlands.Group.GL.IntegralSubgroup
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Product measures on the upper block radical

The coordinate product measure is right invariant by triangularity of right
translation. Its mass on the integral subgroup is the product of the masses
of the integral boxes in the upper blocks. -/

noncomputable section

open MeasureTheory Measure Set

namespace Langlands.GeneralLinear.BlockShape

universe u

variable {n : ℕ} (B : BlockShape n) (R : Type u) [CommRing R]

/-- An upper radical matrix is integral precisely when its upper entries are integral. -/
theorem radicalMatrix_mem_integralSubgroup_iff (O : Subring R)
    (X : B.RadicalCoordinates R) :
    B.radicalMatrix R X ∈ GeneralLinearGroup.integralSubgroup (Fin n) O ↔
      ∀ ij a b, X ij a b ∈ O := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun h ij a b => ?_, fun h => ?_⟩
  · rw [← B.radicalMatrix_apply_upper R X ij.property]
    exact h.1 _ _
  · have hA (x y : Fin n) : B.radicalMatrix R X x y ∈ O := by
      obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
      obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
      change B.radicalMatrix R X (B.index i a) (B.index j b) ∈ O
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [B.radicalMatrix_apply_upper R X hij]
        exact h ⟨(i, j), hij⟩ a b
      · rw [B.radicalMatrix_apply_same R X i]
        split <;> simp
      · rw [B.radicalMatrix_apply_lower R X hji]
        exact O.zero_mem
    refine ⟨hA, fun x y => ?_⟩
    let A : Matrix (Fin n) (Fin n) O := fun i j => ⟨B.radicalMatrix R X i j, hA i j⟩
    have hmap : O.subtype.mapMatrix A = (B.radicalMatrix R X).val := rfl
    change (B.radicalMatrix R X)⁻¹.val x y ∈ O
    rw [B.radicalMatrix_inv R X, ← hmap, ← O.subtype.map_adjugate]
    exact (A.adjugate x y).property

section Measure

variable [MeasurableSpace R] [MeasurableSpace (B.unipotentRadical R)]

/-- The image of the product of the block measures in the upper block radical. -/
def radicalCoordinateMeasure
    (ν : (ij : B.UpperPair) → Measure (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R)) :
    Measure (B.unipotentRadical R) :=
  (Measure.pi ν).map (B.radicalCoordinates R).symm

variable [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R]
  [BorelSpace R] [BorelSpace (B.unipotentRadical R)]

/-- The block product measure is left Haar when every block measure is additive Haar. -/
theorem radicalCoordinateMeasure_isHaar
    (ν : (ij : B.UpperPair) → Measure (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R))
    [∀ ij, SigmaFinite (ν ij)] [∀ ij, (ν ij).IsAddHaarMeasure] :
    (B.radicalCoordinateMeasure R ν).IsHaarMeasure :=
  B.coordinateHaar_of_triangular R HarmonicAnalysis.finiteTriangularTranslation ν

/-- The coordinate product measure of additive left-invariant block measures
is right invariant on the radical. -/
theorem radicalCoordinateMeasure_isMulRightInvariant
    (ν : (ij : B.UpperPair) → Measure (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R))
    [∀ ij, SigmaFinite (ν ij)] [∀ ij, (ν ij).IsAddLeftInvariant] :
    (B.radicalCoordinateMeasure R ν).IsMulRightInvariant := by
  let Block (ij : B.UpperPair) := Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R
  let (ij : B.UpperPair) : SecondCountableTopology (Block ij) :=
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → R))
  let (ij : B.UpperPair) : MeasurableAdd₂ (Block ij) := ⟨continuous_add.measurable⟩
  constructor
  intro a
  let e := B.radicalCoordinatesHomeomorph R
  let T (X : B.RadicalCoordinates R) := e (e.symm X * a)
  let f (X : B.RadicalCoordinates R) := T X - X
  have hf : Continuous f :=
    (e.continuous.comp (e.symm.continuous.mul continuous_const)).sub continuous_id
  have hdep (ij : B.UpperPair) (X Y : B.RadicalCoordinates R)
      (h : ∀ kl : B.UpperPair,
        kl.val.2.val - kl.val.1.val < ij.val.2.val - ij.val.1.val → X kl = Y kl) :
      f X ij = f Y ij := by
    change (B.radicalCoordinates R ((B.radicalCoordinates R).symm X * a) - X) ij =
      (B.radicalCoordinates R ((B.radicalCoordinates R).symm Y * a) - Y) ij
    simp only [Pi.sub_apply, B.radicalCoordinates_mul R, Equiv.apply_symm_apply,
      add_assoc, add_sub_cancel_left]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hi : ij.val.1.val < k.val.val := k.property.1
    have hj : k.val.val < ij.val.2.val := k.property.2
    rw [h ⟨(ij.val.1, k), k.property.1⟩ (by dsimp; omega)]
  have hp : MeasurePreserving T (Measure.pi ν) (Measure.pi ν) := by
    have ht := HarmonicAnalysis.finiteTriangularTranslation B.UpperPair Block ν
      (fun ij => ij.val.2.val - ij.val.1.val) f hf.measurable hdep
    convert ht using 1
    funext X ij
    exact (sub_add_cancel _ _).symm
  have hmap : (fun x : B.unipotentRadical R => x * a) ∘ e.symm = e.symm ∘ T := by
    funext X
    simp [T]
  have hm : Measurable (fun x : B.unipotentRadical R => x * a) :=
    (continuous_id.mul continuous_const).measurable
  change ((Measure.pi ν).map e.symm).map (· * a) = (Measure.pi ν).map e.symm
  rw [Measure.map_map hm e.symm.measurable, hmap,
    ← Measure.map_map e.symm.measurable hp.measurable, hp.map_eq]

/-- The mass of the integral part of the radical is the product of the integral block masses. -/
theorem radicalCoordinateMeasure_integralSubgroup
    (O : Subring R) (hO : MeasurableSet (O : Set R))
    (ν : (ij : B.UpperPair) → Measure (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R))
    [∀ ij, SigmaFinite (ν ij)] :
    B.radicalCoordinateMeasure R ν
      {u | u.val.val ∈ GeneralLinearGroup.integralSubgroup (Fin n) O} =
      ∏ ij, ν ij {X | ∀ a b, X a b ∈ O} := by
  let S (ij : B.UpperPair) : Set (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R) :=
    {X | ∀ a b, X a b ∈ O}
  have hS (ij : B.UpperPair) : MeasurableSet (S ij) := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => Matrix.measurable_apply hO
  let e := B.radicalCoordinatesHomeomorph R
  let (ij : B.UpperPair) :
      SecondCountableTopology (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R) :=
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → R))
  have hbox : MeasurableSet (univ.pi S) := MeasurableSet.univ_pi hS
  have hset :
      {u : B.unipotentRadical R | u.val.val ∈ GeneralLinearGroup.integralSubgroup (Fin n) O} =
        e ⁻¹' (univ.pi S) := by
    ext u
    have he : B.radicalMatrix R (e u) = u.val.val :=
      congrArg (fun v : B.unipotentRadical R => v.val.val) (e.symm_apply_apply u)
    simp only [mem_ofPred, mem_preimage, mem_pi, mem_univ, true_implies, S]
    rw [← he]
    exact B.radicalMatrix_mem_integralSubgroup_iff R O (e u)
  change ((Measure.pi ν).map e.symm) _ = _
  rw [hset, Measure.map_apply e.symm.measurable (e.measurable hbox), ← preimage_comp,
    e.self_comp_symm, preimage_id, Measure.pi_pi]

end Measure

end Langlands.GeneralLinear.BlockShape
