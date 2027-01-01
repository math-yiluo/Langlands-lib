import Langlands.Endoscopy.TwistedTransferFactor.SplittingFormula
import Langlands.Endoscopy.TwistedTransferFactor.SplittingPathProof
import Langlands.LinearAlgebra.RootDatumZeroFace

/-! # Comparison of splitting paths with the ordinary inversion formula -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [Infinite K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
  {X Y : SplittingFrame B θ i a} {σ : K ≃ₐ[F] K}

private local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

private theorem roots_path (P : SplittingPath X Y σ) (j : d.rootIndex) :
    characterLattice.galoisRepresentation F K T σ (transportedRoot d Y.e j) =
      transportedRoot d X.e (P.w.val.indexEquiv ((d.galoisAction σ).indexEquiv j)) :=
  Splitting.root_transport d X.maximal X.conjugates Y.conjugates σ (B.n P.w) P.t P.coset
    P.w ((titsAction d.toSplitPinning B.n B.canonical).1 P.w) j

omit [Infinite K] in
private theorem point_formula (P : SplittingPath X Y σ) :
    affinePointsTarget T.toGrp i (CommAlgCat.of F K) P.value =
      X.h * basePoints F K G (Splitting.corrected d.toSplitPinning B.n
        (fun j => a (transportedRoot d X.e j)) P.w) * (σ • Y.h)⁻¹ := by
  let f := (basePoints F K T.toGrp).toMonoidHom.comp
    (rationalPoints.map (CommGroupScheme.groupHom X.e.hom))
  have hx : P.x = f (Splitting.torusPart d.toSplitPinning
      (fun j => a (transportedRoot d X.e j)) P.w) := by
    symm
    unfold Splitting.torusPart SplittingPath.x SplittingAction.product
    apply Splitting.map_product f (Equiv.refl d.rootIndex) (fun _ => Iff.rfl)
    intro j
    rw [Splitting.eval_comp d, Splitting.eval, MulEquiv.symm_apply_apply]
    rfl
  have hr := ((splittingPath P).2.2.2.2 P.value).mpr rfl
  unfold SplittingPath.Represents at hr
  have hxf (t) : affinePointsTarget T.toGrp i (CommAlgCat.of F K) (f t) =
      X.h * Splitting.embed d t * X.h⁻¹ := Splitting.conjugating d X.conjugates t
  rw [hr, hx, hxf,
    Splitting.corrected, map_mul, mul_assoc _ X.h⁻¹ X.h, inv_mul_cancel, mul_one]
  rw [← mul_assoc X.h]
  rfl

private theorem diagonal_formula (P : SplittingPath X X σ) :
    P.x = splittingTorusPart d a X.e σ := by
  let β := transportedRoot d X.e
  let ρ := characterLattice.galoisRepresentation F K T
  let δ := (d.galoisAction σ).indexEquiv
  have inj : Function.Injective β := by
    intro j k he
    apply d.toSplitPinning.rootDatum.root.injective
    exact (cancel_epi X.e.inv).mp he
  have hinv (j : d.rootIndex) : ρ σ⁻¹ (β j) = β (δ.symm (P.w.val.indexEquiv.symm j)) := by
    have eq : ρ σ (β (δ.symm (P.w.val.indexEquiv.symm j))) = β j := by
      rw [show ρ σ (β _) = β (P.w.val.indexEquiv (δ _)) from roots_path P _,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← eq, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  unfold SplittingPath.x SplittingAction.product splittingTorusPart
  apply finprod_congr
  intro j
  refine finprod_congr_Prop ?_ ?_
  · apply propext
    apply and_congr_right
    intro _
    let k := δ.symm (P.w.val.indexEquiv.symm j)
    have hp : d.toSplitPinning.base.IsPos ((P.w⁻¹).val.indexEquiv j) ↔
        d.toSplitPinning.base.IsPos k := by
      have h : d.toSplitPinning.base.IsPos (δ k) ↔ d.toSplitPinning.base.IsPos k :=
        LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based d.toSplitPinning.base
          (d.galoisAction σ) (B.rational.1 σ) k
      rw [show δ k = P.w.val.indexEquiv.symm j from δ.apply_symm_apply _] at h
      exact h
    rw [hp]
    constructor
    · intro h l hl
      have he : l = k := inj (hl.trans (hinv j))
      exact he.symm ▸ h
    · exact fun h => h k (hinv j).symm
  · intro _
    exact Splitting.eval_eq _ _ _

theorem splittingFormula : SplittingFormulaStatement.{u} := by
  intro F K _ _ _ _ G _ _ T d α B θ i a X Y σ P
  refine ⟨roots_path P, point_formula P, ?_, diagonal_formula⟩
  intro τ Q he
  have hw : P.w = Q.w := by
    apply (titsAction d.toSplitPinning B.n B.canonical).2.1 _ _ P.t Q.t
    apply (basePoints F K G).injective
    rw [map_mul, map_mul]
    exact P.coset.symm.trans ((congrArg (X.h⁻¹ * ·) he).trans Q.coset)
  refine ⟨hw, Splitting.target_injective X.maximal ?_⟩
  rw [point_formula P, point_formula Q, hw, he]

end Langlands.Endoscopy.TwistedTransferFactor
