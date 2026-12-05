import Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements
import Langlands.Covering.KazhdanPatterson.KPOppositeGenericCore
import Langlands.Covering.KazhdanPatterson.KPOppositeJacquetLeviTransport
import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity

/-! # Generic nonzero intertwiners from the opposite to the standard induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 1600000 in
/-- For an irreducible genuine representation `τ` of the covered Levi of a block shape and
injective integer exponents `a`, for all but finitely many real `s` there is a nonzero
intertwiner from the normalized induction of `τ_s` along the opposite parabolic to its normalized
induction along the standard parabolic. -/
theorem kpOppositeGenericIntertwiner : KPOppositeGenericIntertwinerStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε B τ a
  let : TopologicalSpace σ.Extension := D.topology
  intro hτ ha
  obtain ⟨J, rfl⟩ := (BlockShape.leviRootSubsetEquiv r).symm.surjective B
  let I := BlockShape.leviRootSubsetEquiv r (kpRootShape r J).reverse
  have hI : kpRootShape r I = (kpRootShape r J).reverse :=
    (BlockShape.leviRootSubsetEquiv r).symm_apply_apply _
  obtain ⟨w, hw⟩ := projection_surjective σ ((kpRootShape r J).reverseMatrix F)
  have hc : ∀ x : σ.Extension,
      x ∈ kpStandardLevi σ I ↔ w⁻¹⁻¹ * x * w⁻¹ ∈ kpStandardLevi σ J := fun x => by
    have h := kpLevi_reversal_conjugation (kpRootShape r J) σ w hw x
    rw [← hI] at h
    exact h
  refine (kpOppositeLevi_genericHom σ D hn I J hI w hw hc τ.obj hτ a ha).subset fun s hs => ?_
  simp only [Set.mem_ofPred_eq] at hs ⊢
  rintro ⟨f, v, hfv⟩
  let τs := (coveredLeviBlockRealPowerTwist (kpRootShape r J) σ D ε
    (fun i => s * (a i : ℝ))).obj τ
  let Xs := (kpOppositeNormalizedInduction σ D hn ε (kpRootShape r J)).obj τs
  let Φ := kpOppositeJacquetLeviIso σ D hn ε I J hI w hw hc τs
  let K' := (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ J)).obj
    ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj
      ((conjugationFunctor w⁻¹ hc).obj τs.obj))
  let τs' := SmoothRep.twist (G := kpStandardLevi σ J)
    (coveredLeviBlockRealPowerCharacter (kpRootShape r J) σ (fun i => s * (a i : ℝ)))
    (isOpen_ker_coveredLeviBlockRealPowerCharacter (kpRootShape r J) σ D
      (fun i => s * (a i : ℝ))) τ.obj
  let f' : K'.representation.IntertwiningMap τs'.representation := f
  let v' : K' := v
  have hfv' : f' v' ≠ 0 := hfv
  let g : ((kpNormalizedJacquet σ D hn ε (kpRootShape r J)).obj Xs).obj.representation.IntertwiningMap
      τs.obj.representation := f'.comp (SmoothRep.hom Φ.hom)
  have hg : g (SmoothRep.hom Φ.inv v') ≠ 0 := by
    change f' (SmoothRep.hom Φ.hom (SmoothRep.hom Φ.inv v')) ≠ 0
    exact (congrArg f' (SmoothRep.hom_inv_apply_of_iso Φ v')).trans_ne hfv'
  let Fr := kpNormalizedFrobenius σ D hn (kpRootShape r J) ε Xs τs
  have hex : ∃ x : Xs.obj, Fr.symm g x ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    have h0 : Fr.symm g = 0 := DFunLike.ext _ _ fun x => by
      rw [h x]
      rfl
    have h1 : g = 0 := by
      have h2 := Fr.apply_symm_apply g
      rw [h0, Fr.map_zero] at h2
      exact h2.symm
    rw [h1]
    rfl
  exact hs ⟨Fr.symm g, hex⟩

end Langlands.KazhdanPatterson
