import Langlands.Endoscopy.Tempered.GeometricProductTransferStatement
import Langlands.Endoscopy.Tempered.LeviProductTransferProof
import Langlands.Endoscopy.Tempered.NormProductProof
import Langlands.Endoscopy.Tempered.WhittakerProductProof

/-! # Absolute transfer on a direct product and the Levi orbital sums: proof

The theorem `geometricProductTransfer_of` derives `GeometricProductTransferStatement` from the
coordinatewise description of the product chart (`NormProductStatement`) and the product formula
for the absolute factor (`WhittakerProductStatement`). The lift law and the invariance of the
Whittaker character are checked coordinate by coordinate, and the orbital sums are compared term
by term, with `LeviOrbitFamily.productSum_piTensor` on pure tensors. The theorem
`geometricProductTransfer` applies it to the Library proofs `normProduct` and `whittakerProduct`.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered.DirectProduct
open SimultaneousTransfer HarmonicAnalysis TraceFormula MeasureTheory QuotientIntegration
open scoped SimultaneousTransfer.PointInstances CategoryTheory.MonObj

universe u w z

attribute [local instance] quotientMeasurable quotientBorel

/-- The product identity for absolute transfer factors, its lift and character laws and the
comparison with the Levi orbital sums follow from the coordinatewise description of the product
chart and the product formula for the absolute factor on the matching locus. -/
theorem geometricProductTransfer_of
    (hN : NormProductStatement.{u,u,w,z}) (hW : WhittakerProductStatement.{u}) :
    GeometricProductTransferStatement.{u,w,z} := by
  intro F _ _ _ _ _ I _ _ D hU ε A B hFB
  obtain ⟨-, -, hS, hM, -, -, -, hL⟩ := hN D hU
  have hW' := @hW F _ _ _ _ _ I _ _
  have hdelta : ∀ y δ, B.delta ε y δ = ∏ i, (A i).delta ε (y i) (δ i) := by
    intro y δ
    by_cases h : productStrong D y ∧ productMatches D y δ
    · have s := (hS y).1 h.1
      have m := (hM y δ).1 h.2
      rw [ProductFormula.delta, dite_eq_left h,
        Finset.prod_congr rfl fun i _ => (by rw [Formula.delta, dite_eq_left ⟨s i, m i⟩] :
          (A i).delta ε (y i) (δ i) = ((A i).terms (y i) (δ i) (s i) (m i)).absolute ε
            (A i).action)]
      exact ((hW'.2.2 ε B.action (fun i => (A i).action) hFB.domain hFB.source
        hFB.target).2.1 _ _ (hFB.pieces y δ h.1 h.2 s m)).2
    · rw [ProductFormula.delta, dite_eq_right h]
      have : ∃ i, ¬ ((D i).Strong (y i) ∧ (D i).Matches (y i) (δ i)) := by
        by_contra hc
        push Not at hc
        exact h ⟨(hS y).2 fun i => (hc i).1, (hM y δ).2 fun i => (hc i).2⟩
      obtain ⟨i, hi⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Formula.delta, dite_eq_right hi])).symm
  refine ⟨hdelta, ?_, ?_, ?_⟩
  · intro κ hlaw y y' e x δ
    rw [hdelta, hdelta]
    have key : ∀ i, (A i).delta ε (y' i) (twistedConj (piTwist (twists D)) x δ i) =
        (κ i (kernelCoordinates (projections D)
          (liftDifference (MonoidHom.piMap (projections D)) e) i) : ℂ)⁻¹ *
          (A i).delta ε (y i) (δ i) := by
      intro i
      have h := hlaw i (kernelCoordinates (projections D)
        (liftDifference (MonoidHom.piMap (projections D)) e) i) (y i) (x i) (δ i)
      rw [MonoidHom.one_apply, Units.val_one, mul_one] at h
      rw [← h]
      congr 1
      simp [kernelCoordinates, liftDifference]
    rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, auxiliaryProduct,
      MonoidHom.comp_apply, externalCharacter, MonoidHom.finsetProd_apply, Units.coe_prod,
      Finset.prod_inv_distrib]
    rfl
  · intro U χ hP
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, true_implies, piTwist_apply]
      exact forall_congr' fun i => by rw [← Subgroup.mem_comap, (hP i).1]
    · intro u hu
      simp only [whittakerCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
      exact Finset.prod_congr rfl fun i _ => (hP i).2 (subgroupCoordinate U i u) (hu i (Set.mem_univ i))
  · intro _ _ dg _ dj _ S T hθ hInt hCL hSw hTw
    have hsource : ∀ y₀ f, sourceSum D S B ε y₀ f = S.productSum y₀ f := by
      intro y₀ f
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdelta]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (hSw i (y₀ i) (r i)).symm
    have hstable : ∀ y₀ h, stableSum D T y₀ h = T.productSum y₀ h := by
      intro y₀ h
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.prod_congr rfl fun i _ => hTw i (y₀ i) (r i), Finset.prod_const_one, one_mul]
    have hpS : ∀ y₀ (f : ∀ i, SchwartzBruhat (D i).source),
        sourceSum D S B ε y₀ (SchwartzBruhat.piTensor f) = ∏ i, S.factorSum i (y₀ i) (f i) := by
      intro y₀ f
      rw [hsource]
      exact S.productSum_piTensor hθ y₀ f
    have hpT : ∀ y₀ (h : ∀ i, SchwartzBruhat (D i).target),
        stableSum D T y₀ (SchwartzBruhat.piTensor h) = ∏ i, T.factorSum i (y₀ i) (h i) := by
      intro y₀ h
      rw [hstable]
      exact T.productSum_piTensor (fun i => (continuous_id : Continuous (MonoidHom.id _))) y₀ h
    refine ⟨hL S.point T.point hCL, hsource, hstable, ?_, ?_, hpS, hpT, ?_⟩
    · intro f h
      simp only [OrbitalMatch, hsource, hstable]
    · intro y₀ hne
      have hz : ∀ f, sourceSum D S B ε y₀ f = 0 := by
        intro f
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [ProductFormula.delta, dite_eq_right fun h => hne ⟨_, h.2⟩, zero_mul]
      exact ⟨hz, fun f h hm => (hm y₀).symm.trans (hz f)⟩
    · intro f h hfh y₀
      rw [hpS, hpT]
      exact Finset.prod_congr rfl fun i _ => hfh i (y₀ i)

/-- The product identity for absolute transfer factors, its lift and character laws and the
comparison with the Levi orbital sums, in all universes. -/
theorem geometricProductTransfer : GeometricProductTransferStatement.{u,w,z} :=
  geometricProductTransfer_of normProduct whittakerProduct

end Langlands.Endoscopy.Tempered.DirectProduct
