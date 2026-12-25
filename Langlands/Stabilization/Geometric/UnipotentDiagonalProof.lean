import Langlands.Stabilization.Geometric.UnipotentDiagonal
import Langlands.Stabilization.Geometric.UnipotentFactorizationProof
import Langlands.Stabilization.Geometric.UnipotentInductionProof
import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinatesProof

/-! # Ordinary unipotent test data from diagonal splitting -/

noncomputable section

open Langlands.Global Finset
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}

/-- Splitting on the diagonal has just one intermediate Levi. -/
theorem UnipotentRawExpansion.diagonal {L : OrbitalLevis A} {W : L.WeylOrders}
    (B : UnipotentRawExpansion W) (M : B.Λ) (y : B.U' M) (d : B.Test M) :
    B.J' M M y d = B.unit M M y * ∑ x, B.ind M M y x * B.J M M x d := by
  rw [B.splitting M M le_rfl, Icc_self, sum_singleton]

/-- A split orbital measure on a tensor test depends on the first factor
only through its orbital evaluation. Hence any two constant terms of the
same test on the group yield the same value. -/
theorem LeviInduction.value_tensor_eq [DecidableEq (Place F)] {S : Finset (Place F)}
    (I : LeviInduction A) {Y : I.M.Enlargement S} {C : Type u} (U : Y.SplitLifts C)
    (y : C) (t : Y.P.tests) {f : A.T.space} {g h : I.M.T.space}
    (hg : I.constantTerm f g) (hh : I.constantTerm f h) :
    OrbitalLift.value (U.measure y) (Y.P.tensor g t) =
      OrbitalLift.value (U.measure y) (Y.P.tensor h t) := by
  let μ := I.M.D.orbital (U.original y)
  have eval := (I.evaluates f g hg μ).symm.trans (I.evaluates f h hh μ)
  have pair (a : I.M.T.space) :
      OrbitalLift.value (U.measure y) (Y.P.tensor a t) =
        (U.ratio y : ℂ) * (I.M.D.invariant μ a * Y.P.orbital (U.added y) t) := by
    have ha := Y.P.pair_apply (I.M.D.orbital (U.original y)) (U.added y) a t
    rw [Y.P.pair_orbital, Finsupp.sum_single_index (by simp), one_mul] at ha
    rw [(U.realizes y).value_eq, U.factors, ha]
  rw [pair, pair, eval]

/-- Recover all the ordinary test identities by splitting on the group and
on each Levi, with no division by a weighted integral. -/
theorem unipotentDiagonal : UnipotentDiagonalStatement.{u,v,w,r} := by
  intro F _ _ _ A p S R B P Q₀ U₀ t hp hf hs hi ha hb hc hu ht
  obtain ⟨Q, hQ, _⟩ := (unipotentFactorization R.X.full).2 Q₀
  subst Q₀
  choose U hU using fun i => ((unipotentFactorization (R.X.sub i)).2 (U₀ i)).exists
  have hU' : (fun i => (U i).toUnipotentLifts) = U₀ := funext hU
  subst U₀
  refine ⟨⟨B, P, Q, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact ((unipotentMeasureCoordinates P _ p hp).2 A.C).mpr ha
  · exact ((unipotentMeasureCoordinates Q.toUnipotentLifts _ _ R.Q.full_unip).2 _).mpr hb
  · intro i
    exact ((unipotentMeasureCoordinates (U i).toUnipotentLifts _ _ (R.Q.sub_unip i)).2 _).mpr (hc i)
  · exact (unipotentProductSupport R.X.full).2.2.1 Q
  · intro i y
    exact ((unipotentInduction (A := A)).2.2 R.X hf hs hi p hp).2 i _
      ((unipotentProductSupport (R.X.sub i)).2.2.1 (U i) y)
  · intro y f
    obtain ⟨d, hd, he, _⟩ := ht f
    rw [← he, B.diagonal]
    simp_rw [hd]
  · intro i y
    obtain ⟨hne, hw⟩ := hu i y _ _ ((U i).factors y)
    refine ⟨t i, hne, ?_⟩
    intro f g hg
    obtain ⟨d, hd, _, hlevi⟩ := ht f
    obtain ⟨h, e, hh, he, hind⟩ := hlevi i
    rw [(R.L.levi i).value_tensor_eq (U i) y (t i) hg hh, ← he, B.diagonal]
    simp_rw [← hd]
    rw [hind, mul_right_comm, hw, mul_assoc]

end Langlands.Stabilization.Geometric
