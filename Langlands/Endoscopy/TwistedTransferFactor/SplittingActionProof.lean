import Langlands.Endoscopy.TwistedTransferFactor.SplittingAction

/-! # Fixedness of the products of transported coroots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus SplittingAction

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem on_eval {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ T)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (c : Kˣ) : onPoints K f (Splitting.eval T ν c) = Splitting.eval T
      (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) c := by
  rw [onPoints, Splitting.eval, Splitting.eval, ← Splitting.basePoints_map,
    rationalPoints.map_apply, Category.assoc]
  rfl

theorem splittingAction : SplittingActionStatement.{u} := by
  intro F K _ _ _ G _ T d θ e b a ha
  have stable (P : d.rootIndex → Prop) (hp : ∀ j, P j ↔ P (b.perm j)) :
      onPoints K θ.hom (product d e a P) = product d e a P := by
    unfold product
    apply Splitting.map_product _ b.perm hp
    intro j
    rw [ha j, b.coroot j, on_eval]
  refine ⟨stable, ?_, ?_⟩
  · intro ζ hζ
    apply stable
    intro j
    have eζ : ζ.symm (b.perm j) = b.perm (ζ.symm j) := by
      apply ζ.injective
      rw [ζ.apply_symm_apply, hζ (ζ.symm j), ζ.apply_symm_apply]
    rw [eζ]
    exact and_congr (b.positive j) (not_congr (b.positive _))
  intro σ
  let P (j : d.rootIndex) := d.toSplitPinning.base.IsPos j ∧
    ∀ k : d.rootIndex, transportedRoot d e k =
      characterLattice.galoisRepresentation F K T σ⁻¹ (transportedRoot d e j) →
        ¬ d.toSplitPinning.base.IsPos k
  have hp (j : d.rootIndex) : P j ↔ P (b.perm j) := by
    refine and_congr (b.positive j) ?_
    have eqv (k : d.rootIndex) : transportedRoot d e (b.perm k) =
        characterLattice.galoisRepresentation F K T σ⁻¹ (transportedRoot d e (b.perm j)) ↔
        transportedRoot d e k =
          characterLattice.galoisRepresentation F K T σ⁻¹ (transportedRoot d e j) := by
      rw [b.root, b.root, characterLattice.galoisRepresentation_precompose, cancel_epi]
    constructor
    · intro h i
      obtain ⟨k, rfl⟩ := b.perm.surjective i
      exact fun he => (not_congr (b.positive k)).mp (h k ((eqv k).mp he))
    · intro h k he
      exact (not_congr (b.positive k)).mpr (h _ ((eqv k).mpr he))
  simpa only [product, P, Splitting.eval_eq, splittingTorusPart] using stable P hp

end Langlands.Endoscopy.TwistedTransferFactor
