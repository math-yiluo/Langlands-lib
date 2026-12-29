import Langlands.Endoscopy.TwistedTransferFactor.SplittingPath
import Langlands.Endoscopy.TwistedTransferFactor.SplittingActionProof
import Langlands.Endoscopy.TwistedTransferFactor.TitsActionProof

/-! # Fixedness and uniqueness of the torus point in the splitting formula -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem point_identity {A : Type*} [Group A] (x h y n t : A)
    (he : h⁻¹ * y = n * t) : x * (h * (n * t⁻¹ * n⁻¹) * h⁻¹) = x * h * n * y⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul.mp he]
  group

private theorem commute_action {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {α : G ≅ G} {θ : T ≅ T} {i : T.toGrp ⟶ G}
    (hi : i ≫ α.hom = CommGroupScheme.groupHom θ.hom ≫ i) (t : Points K T) :
    affinePointsTarget T.toGrp i (CommAlgCat.of F K) (onPoints K θ.hom t) =
      affinePointsTarget G α.hom (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp i (CommAlgCat.of F K) t) := by
  change (t ≫ (CommGroupScheme.groupHom θ.hom).hom.hom) ≫ i.hom.hom =
    (t ≫ i.hom.hom) ≫ α.hom.hom.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun j : T.toGrp ⟶ G => t ≫ j.hom.hom) hi.symm

theorem splittingPath : SplittingPathStatement.{u} := by
  intro F K _ _ _ G _ _ T d α B θ i a X Y σ P
  let : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have hσ : affinePointsTarget G α.hom (CommAlgCat.of F K) (σ • Y.h) = σ • Y.h := by
    rw [← Splitting.smul_target, Y.fixed]
  have ht := ((titsAction d.toSplitPinning B.n B.canonical).2.2.2 B.action P.w).2 P.t
  have hc : basePoints F K G ((B.n P.w).val * rationalPoints.map d.toSplitPinning.inclusion P.t) =
      X.h⁻¹ * (σ • Y.h) := by rw [map_mul]; exact P.coset.symm
  obtain ⟨hw, hn⟩ := ht (by
    apply (basePoints F K G).injective
    rw [Splitting.basePoints_map, hc, map_mul, map_inv, X.fixed, hσ])
  have hn' : affinePointsTarget G α.hom (CommAlgCat.of F K) (basePoints F K G (B.n P.w).val) =
      basePoints F K G (B.n P.w).val := by rw [← Splitting.basePoints_map, hn]
  have hcomm : Function.Commute P.w.val.indexEquiv X.roots.perm := by
    intro j
    have h := X.compatible P.w j
    rwa [hw] at h
  have hx : onPoints K θ.hom P.x = P.x :=
    (splittingAction X.roots a X.invariant).2.1 _ hcomm
  have hv : P.Represents P.value := by
    unfold SplittingPath.Represents SplittingPath.value
    rw [map_mul, Splitting.conjugating d X.conjugates, ← Splitting.conj_embed,
      map_inv]
    exact point_identity _ _ _ _ _ P.coset
  refine ⟨hw, hn', hx, ?_, fun z => ?_⟩
  · apply Splitting.target_injective X.maximal
    unfold SplittingPath.Represents at hv
    rw [commute_action X.intertwine, hv, map_mul, map_mul, map_mul,
      ← commute_action X.intertwine, hx, X.fixed, hn', map_inv, hσ]
  · exact ⟨fun hz => Splitting.target_injective X.maximal (hz.trans hv.symm),
      fun he => he.symm ▸ hv⟩

end Langlands.Endoscopy.TwistedTransferFactor
