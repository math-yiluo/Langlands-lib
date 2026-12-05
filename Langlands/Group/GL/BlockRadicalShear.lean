import Langlands.Group.GL.BlockUnipotentHaarProof
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Multiplication in complementary block coordinates

Multiplication of two parts of an upper block radical has the effect of a triangular
translation on the product of the additive block measures. The result holds in both
orders of multiplication. -/

noncomputable section

open MeasureTheory Measure

namespace Langlands.GeneralLinear.BlockShape

universe u

variable {n : ℕ} (B : BlockShape n) (R : Type u) [CommRing R]

/-- The rectangular block at a strictly upper pair. -/
abbrev RadicalBlock (ij : B.UpperPair) :=
  Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) R

/-- Coordinates supported on a chosen set of upper block pairs. -/
abbrev RadicalPatternCoordinates (P : B.UpperPair → Prop) :=
  (ij : Subtype P) → B.RadicalBlock R ij.val

/-- A partial set of block coordinates gives a radical element by setting the other
blocks to zero. -/
def radicalPattern (P : B.UpperPair → Prop) [DecidablePred P]
    (X : B.RadicalPatternCoordinates R P) : B.unipotentRadical R :=
  (B.radicalCoordinates R).symm fun ij => if h : P ij then X ⟨ij, h⟩ else 0

private def maskRadicalCoordinates (P : B.UpperPair → Prop) [DecidablePred P]
    (X : B.RadicalCoordinates R) : B.RadicalCoordinates R :=
  fun ij => if P ij then X ij else 0

private theorem mask_add_mask_compl (P : B.UpperPair → Prop) [DecidablePred P]
    (X : B.RadicalCoordinates R) (ij : B.UpperPair) :
    B.maskRadicalCoordinates R P X ij + B.maskRadicalCoordinates R (fun ij => ¬P ij) X ij =
      X ij := by
  by_cases h : P ij <;> simp [maskRadicalCoordinates, h]

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- Filling the selected blocks of the radical is continuous. -/
theorem continuous_radicalPattern (P : B.UpperPair → Prop) [DecidablePred P] :
    Continuous (B.radicalPattern R P) := by
  apply (B.continuous_radicalCoordinates_symm R).comp
  apply continuous_pi
  intro ij
  by_cases h : P ij
  · simpa only [dite_eq_left h] using
      (continuous_apply (A := fun k : Subtype P => B.RadicalBlock R k.val) ⟨ij, h⟩)
  · simp only [dite_eq_right h]
    exact continuous_const

omit [IsTopologicalRing R] in
private theorem continuous_maskRadicalCoordinates (P : B.UpperPair → Prop) [DecidablePred P] :
    Continuous (B.maskRadicalCoordinates R P) := by
  apply continuous_pi
  intro ij
  by_cases h : P ij
  · simpa only [maskRadicalCoordinates, ite_eq_left h] using
      (continuous_apply ij : Continuous fun X : B.RadicalCoordinates R => X ij)
  · simp only [maskRadicalCoordinates, ite_eq_right h]
    exact continuous_const

end Topology

private def radicalProductCoordinates (P : B.UpperPair → Prop) [DecidablePred P] (reverse : Bool)
    (X : B.RadicalCoordinates R) : B.RadicalCoordinates R :=
  let a := (B.radicalCoordinates R).symm (B.maskRadicalCoordinates R P X)
  let b := (B.radicalCoordinates R).symm (B.maskRadicalCoordinates R (fun ij => ¬P ij) X)
  B.radicalCoordinates R (bif reverse then b * a else a * b)

private theorem radicalProductCorrection_depends (P : B.UpperPair → Prop) [DecidablePred P]
    (reverse : Bool) (ij : B.UpperPair) (X Y : B.RadicalCoordinates R)
    (h : ∀ kl : B.UpperPair,
      kl.val.2.val - kl.val.1.val < ij.val.2.val - ij.val.1.val → X kl = Y kl) :
    (B.radicalProductCoordinates R P reverse X - X) ij =
      (B.radicalProductCoordinates R P reverse Y - Y) ij := by
  have hrev (Z : B.RadicalCoordinates R) :
      B.maskRadicalCoordinates R (fun ij => ¬P ij) Z ij + B.maskRadicalCoordinates R P Z ij =
        Z ij :=
    (add_comm _ _).trans (B.mask_add_mask_compl R P Z ij)
  cases reverse <;>
    simp only [Pi.sub_apply, radicalProductCoordinates, Bool.cond_false, Bool.cond_true,
      B.radicalCoordinates_symm_mul_symm R, B.mask_add_mask_compl R P, hrev, add_sub_cancel_left]
  all_goals
    apply Finset.sum_congr rfl
    intro k _
    have hi : ij.val.1.val < k.val.val := k.property.1
    have hj : k.val.val < ij.val.2.val := k.property.2
    simp only [maskRadicalCoordinates]
    rw [h ⟨(ij.val.1, k), k.property.1⟩ (by dsimp; omega),
      h ⟨(k, ij.val.2), k.property.2⟩ (by dsimp; omega)]

section Measure

variable [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R]

private theorem measurePreserving_radicalProductCoordinates (P : B.UpperPair → Prop)
    [DecidablePred P] (reverse : Bool) (ν : (ij : B.UpperPair) → Measure (B.RadicalBlock R ij))
    [∀ ij, SigmaFinite (ν ij)] [∀ ij, (ν ij).IsAddLeftInvariant] :
    MeasurePreserving (B.radicalProductCoordinates R P reverse) (Measure.pi ν) (Measure.pi ν) := by
  let f : B.RadicalCoordinates R → B.RadicalCoordinates R :=
    fun X => B.radicalProductCoordinates R P reverse X - X
  let (ij : B.UpperPair) : SecondCountableTopology (B.RadicalBlock R ij) :=
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → R))
  let (ij : B.UpperPair) : MeasurableAdd₂ (B.RadicalBlock R ij) :=
    ⟨continuous_add.measurable⟩
  have ha := (B.continuous_radicalCoordinates_symm R).comp
    (B.continuous_maskRadicalCoordinates R P)
  have hb := (B.continuous_radicalCoordinates_symm R).comp
    (B.continuous_maskRadicalCoordinates R (fun ij => ¬P ij))
  have hc : Continuous (B.radicalProductCoordinates R P reverse) := by
    cases reverse
    · exact (B.continuous_radicalCoordinates R).comp (ha.mul hb)
    · exact (B.continuous_radicalCoordinates R).comp (hb.mul ha)
  have hf : Measurable f := (hc.sub continuous_id).measurable
  have hp := HarmonicAnalysis.finiteTriangularTranslation B.UpperPair (B.RadicalBlock R) ν
    (fun ij => ij.val.2.val - ij.val.1.val) f hf
    (B.radicalProductCorrection_depends R P reverse)
  convert hp using 1
  funext X ij
  exact (sub_add_cancel _ _).symm

variable [MeasurableSpace (B.unipotentRadical R)] [BorelSpace (B.unipotentRadical R)]

/-- In either order, multiplication of elements supported on complementary sets of strictly
upper blocks pushes the product of the additive block measures to their full product in radical
coordinates. The factor supported on `P` comes second when `reverse` is true. -/
theorem measurePreserving_radicalPattern_mul (P : B.UpperPair → Prop) [DecidablePred P]
    (reverse : Bool) (ν : (ij : B.UpperPair) → Measure (B.RadicalBlock R ij))
    [∀ ij, SigmaFinite (ν ij)] [∀ ij, (ν ij).IsAddLeftInvariant] :
    MeasurePreserving
      (fun p : B.RadicalPatternCoordinates R P × B.RadicalPatternCoordinates R (fun ij => ¬P ij) =>
        let a := B.radicalPattern R P p.1
        let b := B.radicalPattern R (fun ij => ¬P ij) p.2
        bif reverse then b * a else a * b)
      ((Measure.pi fun ij : Subtype P => ν ij.val).prod
        (Measure.pi fun ij : {ij // ¬P ij} => ν ij.val))
      ((Measure.pi ν).map (B.radicalCoordinates R).symm) := by
  let (ij : B.UpperPair) : SecondCountableTopology (B.RadicalBlock R ij) :=
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → R))
  let (ij : Subtype P) : SecondCountableTopology (B.RadicalBlock R ij.val) := inferInstance
  let (ij : {ij // ¬P ij}) : SecondCountableTopology (B.RadicalBlock R ij.val) := inferInstance
  let : BorelSpace (B.RadicalCoordinates R) := Pi.borelSpace
  let e := MeasurableEquiv.piEquivPiSubtypeProd (B.RadicalBlock R) P
  have he := (measurePreserving_piEquivPiSubtypeProd ν P).symm e
  have hrad : MeasurePreserving (B.radicalCoordinates R).symm (Measure.pi ν)
      ((Measure.pi ν).map (B.radicalCoordinates R).symm) :=
    ⟨(B.continuous_radicalCoordinates_symm R).measurable, rfl⟩
  have hmul :
      Continuous
        (fun p : B.RadicalPatternCoordinates R P × B.RadicalPatternCoordinates R (fun ij => ¬P ij) =>
          let a := B.radicalPattern R P p.1
          let b := B.radicalPattern R (fun ij => ¬P ij) p.2
          bif reverse then b * a else a * b) := by
    have ha := (B.continuous_radicalPattern R P).comp
      (continuous_fst (Y := B.RadicalPatternCoordinates R (fun ij => ¬P ij)))
    have hb := (B.continuous_radicalPattern R (fun ij => ¬P ij)).comp
      (continuous_snd (X := B.RadicalPatternCoordinates R P))
    cases reverse
    · exact ha.mul hb
    · exact hb.mul ha
  refine (hrad.comp ((B.measurePreserving_radicalProductCoordinates R P reverse ν).comp he)).congr
    hmul.measurable ?_
  apply Filter.Eventually.of_forall
  intro p
  change (B.radicalCoordinates R).symm (B.radicalProductCoordinates R P reverse (e.symm p)) = _
  have hP : B.maskRadicalCoordinates R P (e.symm p) =
      fun ij => if h : P ij then p.1 ⟨ij, h⟩ else 0 := by
    funext ij
    by_cases h : P ij <;>
      simp [e, maskRadicalCoordinates, h]
  have hPc : B.maskRadicalCoordinates R (fun ij => ¬P ij) (e.symm p) =
      fun ij => if h : ¬P ij then p.2 ⟨ij, h⟩ else 0 := by
    funext ij
    by_cases h : P ij <;>
      simp [e, maskRadicalCoordinates, h]
  simp only [radicalProductCoordinates, Equiv.symm_apply_apply, hP, hPc, radicalPattern]

end Measure

end Langlands.GeneralLinear.BlockShape
