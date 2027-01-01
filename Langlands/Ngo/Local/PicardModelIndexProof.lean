import Langlands.Ngo.Local.PicardModelIndex
import Langlands.Ngo.Local.PicardSequenceProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof

/-! # Sequences and the component index of the local Picard lattice -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.IdentityComponent
open Langlands.IndSchemePresentation

namespace Langlands.Ngo.Local
namespace PicardModelIndex

private theorem finite_index {E D Λ : Type*} [CommGroup E] [CommGroup D] [CommGroup Λ]
    (f : E →* D) (hf : Function.Surjective f) (l : Λ →* E)
    (h : ∀ x : ℕ → E, ∃ (j : ℕ → Λ) (y : ℕ → E),
      (∀ i, x i = l (j i) * y i) ∧ (Set.range fun i => f (y i)).Finite) :
    (f.comp l).range.FiniteIndex := by
  let H := (f.comp l).range
  let q := QuotientGroup.mk' H
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  by_contra! hinf
  let z := Infinite.natEmbedding (D ⧸ H)
  choose x hx using fun i => ((QuotientGroup.mk'_surjective H).comp hf) (z i)
  obtain ⟨j, y, hy, hfin⟩ := h x
  apply Set.infinite_range_of_injective z.injective
  apply (hfin.image q).subset
  rintro _ ⟨i, rfl⟩
  refine ⟨f (y i), ⟨i, rfl⟩, ?_⟩
  have hj : q (f (l (j i))) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨j i, rfl⟩
  have hi : q (f (x i)) = z i := hx i
  rwa [hy, map_mul, map_mul, hj, one_mul] at hi

private theorem finite_components {K : Type u} [Field K]
    (B : GroupScheme (Spec (CommRingCat.of K))) [LocallyOfFiniteType B.X.hom]
    (z : B.affinePoints (CommAlgCat.of K (ℕ → K))) :
    (Set.range fun i => pointComponent B ((rationalCoeffEquiv K B).symm
      (B.affinePointMap (sequenceEval K i) z))).Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  let : DiscreteTopology (_root_.ConnectedComponents B.X.left) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro d
    obtain ⟨p, rfl⟩ := _root_.ConnectedComponents.surjective_coe d
    rw [← _root_.ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof B.X.left p
  have hc := _root_.ConnectedComponents.continuous_coe.comp z.left.continuous
  apply (isCompact_range hc).finite_of_discrete.subset
  rintro _ ⟨i, rfl⟩
  have he := rationalCoeffEquiv_left K B ((rationalCoeffEquiv K B).symm
    (B.affinePointMap (sequenceEval K i) z))
  rw [MulEquiv.apply_symm_apply] at he
  refine ⟨((algSpec (CommRingCat.of K)).map (sequenceEval K i).op).left
    (IdentityComponent.basePoint K), ?_⟩
  exact congrArg (fun g => _root_.ConnectedComponents.mk (g (IdentityComponent.basePoint K))) he

end PicardModelIndex

open PicardModelIndex in
set_option maxHeartbeats 3000000 in
theorem picardModelIndex : PicardModelIndexStatement.{u} := by
  intro k _ _ G _ p b χ ε c hc K a ha A J _ B β ρ hsur hnat P Λ _ l hl r
  obtain ⟨hs, -, e, -, he, -⟩ := pointComponents k J
  let f := (componentProjection k J).comp (β.toMonoidHom.comp (ρ A))
  rw [MonoidHom.map_range]
  change (f.comp l).range.FiniteIndex
  apply finite_index f (hs.comp (β.surjective.comp hsur)) l
  intro x
  obtain ⟨j, z, hz⟩ := (picardSequence c hc a ha P).2 Λ l hl x
  let R := CommAlgCat.of K (ℕ → K)
  refine ⟨j, fun i => (c.picard a).map (sequenceEval K i) z, hz, ?_⟩
  have : LocallyOfFiniteType B.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd J.X.hom (baseMap k K)))
  apply Set.Finite.of_finite_image _ e.injective.injOn
  apply (finite_components B (ρ R z)).subset
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨i, ?_⟩
  change _ = e (componentProjection k J (β (ρ A ((c.picard a).map (sequenceEval K i) z))))
  rw [he, hnat R A (sequenceEval K i)]
  unfold geometricPointComponent
  dsimp only [β, MulEquiv.trans_apply]
  rw [MulEquiv.symm_apply_apply]

end Langlands.Ngo.Local
