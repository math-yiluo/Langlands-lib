import Langlands.Endoscopy.Weighted.FacetSubgroupCarryInputs
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetRestrictedHeightProof
import Langlands.Endoscopy.Weighted.FacetNormalization

/-! # Reduction of the subgroup carry to the apartment input -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

open PositionDescent in
/-- The subgroup carry follows from the apartment input. -/
theorem facetSubgroupCarryReduction : FacetSubgroupCarryReductionStatement.{i,x,y,r,u} := by
  intro hA D R S U k _ _ N hN hrank F _ _ _ _ A B P C M W t hW hC g hg s hs h i hi hM
    v r hv n hex
  obtain ⟨w', m, hb⟩ := hA hN hrank W t hW hC g hg s hs h i hi hM v r hv n hex
  let n' := rationalPoints.map i m * n
  -- Character values at the tame point have rational valuations.
  have hval : ∀ χ : rationalCharacters C.G, ∃ q : ℚ,
      LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
        (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F (SeparableClosure F))
          (g ≫ χ.toMul.hom.hom)).val = ((q : ℝ) : WithTop ℝ) := by
    intro χ
    have hmem : ((Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F (SeparableClosure F))
        (g ≫ χ.toMul.hom.hom)).val : SeparableClosure F) ∈ B.tameField := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ =>
        character_fixed C.G g χ σ (hg σ hσ)
    obtain ⟨q, -, hqe⟩ := val_tame hmem (Units.ne_zero _)
    exact ⟨q, hqe⟩
  choose qg hqg using hval
  have hadd : ∀ χ ψ, qg (χ + ψ) = qg χ + qg ψ := by
    intro χ ψ
    have e := hqg (χ + ψ)
    rw [rationalCharacters.comp_add g χ ψ, map_mul, Units.val_mul, AddValuation.map_mul,
      hqg χ, hqg ψ, ← WithTop.coe_add, WithTop.coe_eq_coe, ← Rat.cast_add] at e
    exact (Rat.cast_injective e).symm
  let Q : rationalCharacters C.G →+ ℚ := AddMonoidHom.mk' qg hadd
  let J : rationalCharacters C.G →+ ℚ :=
    -((Int.castAddHom ℚ).comp (rationalCharacterValuation C.G n').toAdd)
  have hJ : ∀ χ, valuationHeight C.G n' χ = ((J χ : ℚ) : ℝ) := by
    intro χ
    simp [J, valuationHeight]
  let H : rationalCharacters C.G →+ ℚ :=
    Q + J - (w' - v).toAddMonoidHom.comp (LeviHeight.restrict C.p C.L)
  have hH (χ) : H χ = qg χ + J χ - (w' - v) (LeviHeight.restrict C.p C.L χ) := rfl
  obtain ⟨c, hcr, -, hcc⟩ :=
    restrictedHeightStatement t hC (Set.Subset.refl R) (𝟙 C.G) (Chart.Restricts.refl C) H
  refine ⟨w' + c, m, ⟨fun χ => ?_, fun d X => ?_⟩⟩
  · rw [hqg χ, hJ χ, ← WithTop.coe_add, WithTop.coe_eq_coe, ← Rat.cast_add, Rat.cast_inj,
      LinearMap.sub_apply, LinearMap.add_apply, hcc χ, hH χ, LinearMap.sub_apply]
    ring
  · exact (SubsystemMotion.splitBound_add_iff (C.rechart g) hcr d _).trans (hb d X)

end Langlands.Endoscopy.Weighted.Facet
