import Langlands.Stabilization.Local.WeightedPadic.CompactContraction
import Langlands.Stabilization.Local.WeightedPadic.ChamberSystem
import Langlands.GroupScheme.Rational.NormKernelContractingPoint
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.UnipotentIntersectionProduct

/-! # Cocharacter points on central rays and their contracting subgroups -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology NNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer BruhatTits.DynamicUnipotentContainment
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : S.toGrp ⟶ X.G} {t : S.toGrp ⟶ M.G}
  {ξ : cocharacterLattice S} {b : Fˣ}

/-- Cocharacter value in the Levi, using the parameter itself, so that
an expanding parameter yields contraction by inverse conjugation. -/
def chamberPoint (t : S.toGrp ⟶ M.G) (ξ : cocharacterLattice S) (b : Fˣ) : rationalPoints M.G :=
  cocharPointHom (CommGroupScheme.groupHom ξ ≫ t) b

theorem chamberPoint_central (hξ : IsCentral (CommGroupScheme.groupHom ξ ≫ t)) (b : Fˣ) :
    chamberPoint t ξ b ∈ Subgroup.center (rationalPoints M.G) := by
  apply schemeCenterPoints_le_center
  rw [chamberPoint, cocharPointHom_apply, cocharPoint_eq]
  exact hξ _ _

theorem chamberPoint_fixed (hξ : (CommGroupScheme.groupHom ξ ≫ t) ≫ M.α.hom =
    CommGroupScheme.groupHom ξ ≫ t) (b : Fˣ) :
    rationalPoints.mapEquiv M.α (chamberPoint t ξ b) = chamberPoint t ξ b := by
  rw [chamberPoint, cocharPointHom_apply, cocharPoint_eq]
  change (_ ≫ (CommGroupScheme.groupHom ξ ≫ t).hom.hom) ≫ M.α.hom.hom.hom = _
  rw [Category.assoc, ← Grp.comp_hom_hom, hξ]

/-- Evaluation of a height on a cocharacter value is the lattice pairing
scaled by the logarithm of the absolute value of the parameter. -/
theorem chamberPoint_height (t : S.toGrp ⟶ M.G) (ξ : cocharacterLattice S) (b : Fˣ)
    (χ : rationalCharacters M.G) :
    (localHeight M.G (chamberPoint t ξ b)).toAdd χ =
      Real.log (LocalField.residueNormalizedAbsoluteValue F (b : F)) *
        (latticePairing S (rationalCharacters.equivCharacterLattice S (characterRestrict t χ)) ξ : ℝ) := by
  let α := rationalCharacters.equivCharacterLattice S (characterRestrict t χ)
  rw [← Real.log_exp ((localHeight _ _).toAdd χ), exp_localHeight, chamberPoint,
    cocharPointHom_apply, cocharPoint_comp_torus, ← rationalCharacterEval_characterRestrict]
  have he := CocharacterUniformizer.rationalCharacterEval_cocharacterPoints F S α ξ b
  rw [show (rationalCharacters.equivCharacterLattice S).symm α = characterRestrict t χ from
    AddEquiv.symm_apply_apply _ _] at he
  rw [he, Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow, mul_comm]

private theorem tendsto_inverse (hb : 1 < LocalField.residueNormalizedAbsoluteValue F (b : F)) :
    Tendsto (fun n : ℕ => ((b⁻¹ : Fˣ) : F) ^ n) atTop (𝓝 0) := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  apply Valued.tendsto_zero_pow_of_v_lt_one
  have hq : (1 : ℝ≥0) < (LocalField.residueCardinality F : ℝ≥0) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have he : LocalField.residueNormalizedAbsoluteValue F (1 : F) <
      LocalField.residueNormalizedAbsoluteValue F (b : F) := by rwa [map_one]
  change (WithZeroMulInt.toNNReal hq.ne_zero (FML.normalizedMultiplicativeValuation F 1) : ℝ) <
    (WithZeroMulInt.toNNReal hq.ne_zero (FML.normalizedMultiplicativeValuation F (b : F)) : ℝ) at he
  rw [NNReal.coe_lt_coe, (WithZeroMulInt.toNNReal_strictMono hq).lt_iff_lt] at he
  have h : ValuativeRel.valuation F (1 : F) < ValuativeRel.valuation F (b : F) :=
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono.lt_iff_lt.mp he
  rw [map_one] at h
  rw [Units.val_inv_eq_inv_val, map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

/-- The radical for a cocharacter is exactly the contraction group of the
corresponding expanding Levi point. -/
theorem chamberPoint_contracts (L : SourceLevi X M) (ht : t ≫ L.L.levi ≫ L.L.incl = i)
    (ξ : cocharacterLattice S) (hb : 1 < LocalField.residueNormalizedAbsoluteValue F (b : F))
    (u : rationalPoints X.G) :
    u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)) ↔
      ContractsBy (L.L.chart.i (chamberPoint t ξ b)) u := by
  let ν := CommGroupScheme.groupHom ξ ≫ i
  have he : L.L.chart.i (chamberPoint t ξ b) = cocharPointHom ν b := by
    rw [L.L.points, chamberPoint, cocharPointHom_apply, cocharPointHom_apply,
      cocharPoint_eq, cocharPoint_eq, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Category.assoc, ht]
  have h := MatrixRepresentation.mem_unipotent_iff_tendsto_conj F ν b⁻¹ (tendsto_inverse hb) u
  rw [he]
  simp only [← MatrixRepresentation.cocharPoint_eq_gmRationalPoint_comp, ← cocharPointHom_apply,
    map_inv, inv_pow, inv_inv] at h
  simpa only [ContractsBy, inv_pow] using h

end Langlands.Stabilization.Local.WeightedPadic
