import Langlands.Endoscopy.Weighted.TorusOrderDescent
import Langlands.Endoscopy.Weighted.UnramifiedStage
import Langlands.Endoscopy.SimultaneousTransfer.StableTransport
import Langlands.Geometry.Building.UnramifiedFixedPointRootDescent
import Langlands.LocalField.FiniteExtensionModuleTopology

/-! # Frobenius on torus points over an unramified stage -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.AlgebraicGeometry.PointTopology _root_.Topology GaloisPointComparison
open scoped CategoryTheory.MonObj ValuativeRel

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace TorusFixedPoints

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    (G : GroupScheme (Spec (CommRingCat.of F)))

private theorem iterate_conjugate (σ : E ≃ₐ[F] E) (x : rationalPoints (baseChanged F E G))
    (n : ℕ) : (rationalConjugate F E G σ)^[n] x = rationalConjugate F E G (σ ^ n) x := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, rationalConjugate_one]
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', rationalConjugate_mul]

private theorem fixed_conjugate [FiniteDimensional F E] [IsGalois F E] [IsAffineHom G.X.hom]
    (σ : E ≃ₐ[F] E) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    (x : rationalPoints (baseChanged F E G)) :
    rationalConjugate F E G σ x = x ↔ ∃ y, rationalExtend F E G y = x := by
  constructor
  · intro hx
    apply exists_rationalExtend_eq_of_fixed_of_isGalois F E
    intro τ
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ τ)
    rw [← iterate_conjugate]
    exact Function.iterate_fixed hx n
  · rintro ⟨y, rfl⟩
    apply (baseChangeCoeffEquiv F E G).injective
    rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
      GaloisPoint.conjugate_extend]

private theorem continuous_conjugate [TopologicalSpace E] [IsTopologicalRing E]
    [IsAffine G.X.left] [IsAffine (baseChanged F E G).X.left]
    (σ : E ≃ₐ[F] E) (hσ : Continuous σ) :
    letI : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
      rationalPointTopology E (baseChanged F E G).X
    Continuous (rationalConjugate F E G σ) := by
  let : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
    rationalPointTopology E (baseChanged F E G).X
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of F E)) := G.affinePointsTopologicalSpace _
  let e := baseChangeCoeffContinuousMulEquiv F E G
  exact e.symm.continuous.comp ((G.continuous_affinePointMap
    (CommAlgCat.ofHom σ.toAlgHom) hσ).comp e.continuous)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (P : PrimeDescent.UnramifiedStage F)

/-- The lower points form a closed subspace of the points over the stage. -/
theorem closed_embedding : IsClosedEmbedding (algebraMap F P.K) := by
  have : IsModuleTopology F P.K := ⟨LocalField.FiniteExtension.spectralTopology_eq_moduleTopology F P.K⟩
  have : T2Space P.K := BruhatTits.localField_t2Space P.K
  let i := (Algebra.ofId F P.K).toLinearMap
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F P.K).injective)
  have h : Function.LeftInverse r i := LinearMap.congr_fun hr
  exact h.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap r)
    (IsModuleTopology.continuous_of_linearMap i)

local notation "TP" T => TorusPointsTensorGalois.baseChanged F P.K T

/-- Extension of rational points identifies the lower torus with the fixed
points of the continuous Frobenius action on its scalar extension. -/
def ofStage (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    [IsAffine (TP T).X.left] : TorusFixedPoints T (TP T) (Module.finrank F P.K) where
  i := rationalExtend F P.K T.toGrp
  closed := SimultaneousTransfer.RegularSlice.closed_extend (J := T.toGrp) (closed_embedding P)
  σ := (rationalConjugate F P.K T.toGrp P.frobenius).toMonoidHom
  cont := by
    have : IsModuleTopology F P.K := ⟨LocalField.FiniteExtension.spectralTopology_eq_moduleTopology F P.K⟩
    exact continuous_conjugate T.toGrp P.frobenius
      (IsModuleTopology.continuous_of_linearMap P.frobenius.toLinearMap)
  period x := by
    refine (iterate_conjugate T.toGrp P.frobenius x _).trans ?_
    rw [← IsGalois.card_aut_eq_finrank, pow_card_eq_one', rationalConjugate_one]
  fixed := fixed_conjugate T.toGrp P.frobenius P.generates

end TorusFixedPoints
end Langlands.Endoscopy.Weighted
