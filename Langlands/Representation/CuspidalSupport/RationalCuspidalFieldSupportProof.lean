import Langlands.Representation.CuspidalSupport.RationalCuspidalFieldSupportStatement
import Langlands.Representation.CuspidalSupport.RationalCuspidalLinearSupportProof
import Langlands.Representation.CuspidalSupport.RationalCenterAlmostFG
import Langlands.Representation.Compact.ProPOrder
import Langlands.Representation.Smooth.Admissibility.ZCompactProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.IntegralModel.GeneralLinearLattice
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof
import Langlands.GroupScheme.IntegralModel.CongruenceProP

/-! # Averaged cuspidal support, smooth coefficients and admissibility -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.CuspidalSupport.GeneralCoefficients

open GroupScheme Aubert.General.RationalPointFamily

universe u r v w

/-- Positive congruence levels in a linear embedding give cofinal compact open
subgroups of invertible pro-order, even without reductivity. -/
theorem exists_averagingLevel (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (k : Type r) [Field k] (hk : ringChar k ≠ ringChar 𝓀[F]) :
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    ∀ U : OpenSubgroup (rationalPoints G), ∃ J : OpenSubgroup (rationalPoints G),
      J ≤ U ∧ IsCompact (J : Set (rationalPoints G)) ∧ Compact.InvertibleProOrder k J.toSubgroup := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := pointTopology
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro U
  have hp : IsUnit (ringChar 𝓀[F] : k) := isUnit_iff_ne_zero.mpr fun h =>
    hk (CharP.ringChar_of_prime_eq_zero (CharP.prime_ringChar 𝓀[F]) h)
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  let M := IntegralModel.SchematicClosureConstruction.closureModel
    (GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)) ρ
  obtain ⟨m, hm⟩ := (LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof F G M).2.2.2
    _ (U.isOpen.mem_nhds U.one_mem)
  have h := M.localField_isProP_congruenceSubgroupAt m
  exact ⟨M.localFieldCongruenceOpenSubgroup m, hm,
    isCompact_iff_compactSpace.mpr h.compactSpace, Compact.InvertibleProOrder.of_isProPSubgroup h hp⟩

/-- The cuspidal support and admissibility theorem for arbitrary coefficient fields
of characteristic different from the residue characteristic. -/
theorem rationalCuspidalSupport : RationalCuspidalSupportStatement.{u, r, v, w} := by
  intro F _ _ _ _ G hG
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  let : TopologicalSpace (rationalPoints G) := pointTopology
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro k _ hk
  have hlevels := exists_averagingLevel F G k hk
  refine ⟨hlevels, ?_⟩
  intro A
  have hV := rationalCuspidalLinearSupport.{u, r, v, v} F G hG k A A.representation A.isSmooth
  refine ⟨hV.1, ?_⟩
  intro hcus
  have havg (J : OpenSubgroup (rationalPoints G)) (hc : IsCompact (J : Set (rationalPoints G)))
      (ha : Compact.InvertibleProOrder k J.toSubgroup) (x : A) :=
    hV.2 hcus A (Compact.normalizedAverage A.representation A.isSmooth J.toSubgroup hc ha) J
      (fun _ hj => Compact.normalizedAverage_apply _ _ _ _ _ hj) x
  refine ⟨havg, ?_, ?_⟩
  · intro D _ x ℓ
    apply isCompact_iUnion
    intro d
    obtain ⟨J, hJ⟩ := (ℓ d).property
    have hk' := rationalCuspidalLinearSupport.{u, r, v, r} F G hG k A A.representation A.isSmooth
    refine hk'.2 hcus k (ℓ d).val J ?_ (x d)
    intro j hj y
    have e := congrArg (fun f : Module.Dual k A => f y) (hJ ⟨j⁻¹, J.inv_mem hj⟩)
    change (ℓ d).val (A.representation ((j⁻¹)⁻¹) y) = (ℓ d).val y at e
    simpa only [inv_inv] using e
  · intro hi K
    refine (ZCompact.isAdmissible A.representation A.isSmooth hi
      (Subgroup.center (rationalPoints G)) le_rfl (rationalCenterAlmostFG F G hG) ?_).2 K
    intro x U
    obtain ⟨J, hJ, hc, ha⟩ := hlevels U
    exact ⟨J, hJ, hc, ha, _, havg J hc ha x, Set.Subset.rfl⟩

end Langlands.CuspidalSupport.GeneralCoefficients
