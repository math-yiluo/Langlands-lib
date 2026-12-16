import Langlands.Endoscopy.Real.CompactBinaryFactorStatement
import Langlands.Endoscopy.Real.CompactBinaryDualProof
import Langlands.Endoscopy.Real.RealEllipticCohomologyProof
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The unique perfect pairing for compact binary twists -/

noncomputable section

namespace Langlands.Endoscopy.Real

namespace CompactBinary

/-- A geometric character is determined by its sign on the negative twist. -/
private def negativeEval : (EllipticCohomology.H1 0 →* ℂˣ) ≃* Dual.fixed :=
  let e := MulEquiv.ofBijective twistClass (twistClass_bijective realEllipticCohomology)
  e.symm.monoidHomCongrLeft.trans (MulEquiv.ofBijective evaluateNegative evaluateNegative_bijective)

/-- The dual sign specifies a geometric character. -/
private def character : Dual.H1 ≃* (EllipticCohomology.H1 0 →* ℂˣ) :=
  (MulEquiv.ofBijective Dual.sign compactBinaryDual.1).trans negativeEval.symm

/-- Evaluation into the double dual, followed by precomposition with `character`. -/
private theorem character_perfect : Perfect character.toMonoidHom.flip := by
  have : Finite (EllipticCohomology.H1 0) :=
    Finite.of_surjective twistClass (twistClass_bijective realEllipticCohomology).2
  have : NeZero ((Monoid.exponent (EllipticCohomology.H1 0) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite (G := EllipticCohomology.H1 0))⟩
  let bidual := (CommGroup.monoidHomMonoidHomEquiv (EllipticCohomology.H1 0) ℂ).symm
  let precomp : ((EllipticCohomology.H1 0 →* ℂˣ) →* ℂˣ) ≃* (Dual.H1 →* ℂˣ) :=
    character.symm.monoidHomCongrLeft
  exact ⟨(bidual.trans precomp).bijective, character.bijective⟩

/-- A perfect pairing has the normalized dual sign at the negative twist. -/
private theorem negative_eval (P : Pairing) (hp : Perfect P) (k : Dual.H1) :
    negativeEval (P.flip k) = Dual.sign k := by
  let e := (MulEquiv.ofBijective P.flip hp.2).trans negativeEval
  change e k = Dual.sign k
  by_cases hk : k = 1
  · rw [hk, map_one, map_one]
  have neg (u : Dual.fixed) (hu : u ≠ 1) : u.val = -1 :=
    ((Dual.mem_fixed_iff _).mp u.property).resolve_left fun h => hu (Subtype.ext h)
  exact Subtype.ext ((neg _ (e.map_ne_one_iff.mpr hk)).trans
    (neg _ ((map_ne_one_iff Dual.sign compactBinaryDual.1.1).mpr hk)).symm)

end CompactBinary

open CompactBinary

/-- The perfect bicharacter is unique and the negative twist reads the dual sign. -/
theorem compactBinaryFactor : CompactBinaryFactorStatement := by
  constructor
  · refine ⟨character.toMonoidHom.flip, character_perfect, ?_⟩
    intro P hp
    have h : P.flip = character.toMonoidHom := by
      apply MonoidHom.ext
      intro k
      apply negativeEval.injective
      exact (negative_eval P hp k).trans (negativeEval.apply_symm_apply (Dual.sign k)).symm
    exact congrArg MonoidHom.flip h
  · intro P hp z t k
    rcases Int.units_eq_one_or z with rfl | rfl
    · rw [ite_eq_left rfl, absolute_trivial]
    · have h : P (twistClass (-1)) k = (Dual.sign k).val :=
        congrArg Subtype.val (negative_eval P hp k)
      rw [ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), absolute, invariant_eq, h]
      apply inv_eq_of_mul_eq_one_right
      rw [← sq]
      exact (Dual.sign k).property

end Langlands.Endoscopy.Real
