import Langlands.Endoscopy.Classification.LocalIndependence
import Langlands.Representation.Character.FiniteFamilyProof
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis
universe u v w i g r o

private theorem onTests (L : LocalGroup.{g}) (ν : Measure L.X) [ν.IsHaarMeasure]
    (hν : ∀ s : Set L.X, IsCompact (closure s) → L.haar s = ν s) (c : LocalGroup.Irr.{g,r} L) :
    L.theta c = Character.distribution ν (L.model c).representation c.property := by
  ext f
  unfold LocalGroup.theta
  rw [Character.distribution_apply, Character.distribution_apply]
  apply congrArg
  apply Subtype.ext
  ext v
  simp only [Character.finiteRankIntegratedAction_coe, Hecke.integratedAction_apply,
    AlgebraicIntegral.integral]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z = 0
  · simp [hz]
  rw [hν]
  apply f.hasCompactSupport.closure_of_subset
  intro x hx
  apply subset_closure
  change f x ≠ 0
  intro he
  apply hz
  change f x • (L.model c).representation x v = z at hx
  rw [he, zero_smul] at hx
  exact hx.symm

private theorem localTheta (L : LocalGroup.{g}) :
    LinearIndependent ℂ (LocalGroup.theta.{g,r} L) := by
  classical
  let μ : Measure L.X := haar
  let ν := haarScalarFactor L.haar μ • μ
  let : ν.IsHaarMeasure :=
    IsHaarMeasure.nnreal_smul μ (haarScalarFactor_pos_of_isHaarMeasure L.haar μ).ne'
  have hν : ∀ s : Set L.X, IsCompact (closure s) → L.haar s = ν s := fun _ hs =>
    measure_isMulInvariant_eq_smul_of_isCompact_closure L.haar μ hs
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let e := (Fintype.equivFin s).symm
  let A := fun j => L.model (e j).val
  have hi : ∀ j, (A j).IsIrreducible := fun j => (e j).val.val.exists_eq.choose_spec.1
  have hne : Pairwise (fun j k => ¬ Nonempty ((A j).representation.Equiv
      (A k).representation)) := by
    intro j k hjk he
    have h := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv (hi j) (hi k)).mpr he
    apply hjk
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact (e j).val.val.exists_eq.choose_spec.2.symm.trans
      (h.trans (e k).val.val.exists_eq.choose_spec.2)
  have h := Character.finiteFamilyLinearIndependence L.X ν _ A
    (fun j => (e j).val.property) hi hne
  have hf : (LocalGroup.theta.{g,r} L ∘ (Subtype.val : s → LocalGroup.Irr.{g,r} L)) ∘ e =
      fun j => Character.distribution ν (A j).representation (e j).val.property := by
    funext j
    exact onTests L ν hν (e j).val
  exact (linearIndependent_equiv' e hf).mp h

theorem localIndependence : LocalIndependenceStatement.{u,v,w,i,g,r,o} := by
  refine ⟨localTheta, ?_⟩
  intro W _ _ K B x
  let L := B.group x
  let F : Distribution L.X →ₗ[ℂ] (SchwartzBruhat L.X → ℂ) :=
    { toFun := fun D => D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hf : Function.Injective F := fun _ _ h => LinearMap.ext fun f => congrFun h f
  exact (localTheta.{g,r} L).map' F (LinearMap.ker_eq_bot.mpr hf)

end Langlands.Endoscopy.Classification
