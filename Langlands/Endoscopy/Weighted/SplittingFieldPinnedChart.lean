import Langlands.Endoscopy.Weighted.SplittingFieldChart
import Langlands.GroupScheme.Reductive.InnerStarWeights

/-! # Pinned charts over the separable closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplittingFieldLift

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality

set_option backward.isDefEq.respectTransparency false

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (φ : SeparableClosure F ≃ₐ[F] K) (P : GaloisPinningData F K G)

local notation "Ω" => SeparableClosure F

/-- The characters of the lifted pinning carry the Galois representation of
`τ` to that of the conjugate automorphism of `K`. -/
theorem sepDatum_galoisRepresentation (τ : Gal(Ω/F)) (χ : (pinningDatum P).X) :
    (sepDatum φ P).weightEquiv ((P.galoisAction ((φ.symm.trans τ).trans φ)).weightEquiv χ) =
      characterLattice.galoisRepresentation F Ω P.torus τ ((sepDatum φ P).weightEquiv χ) := by
  let := fieldAlgebra φ
  have := fieldTower φ
  have := fieldAlgebraic φ
  change (datum P).weightMap ((P.galoisAction _).weightMap χ) = _
  rw [StarActionIndependence.galoisAction_weightMap_apply]
  exact datum_galoisRepresentation P _ τ (fun x => (φ.symm_apply_apply _).symm) χ

/-- **The pinned chart over the separable closure.** -/
theorem pinnedChart_sep {Γ : Type*} [Group Γ] (r : Γ →* (pinningDatum P).datum.Aut)
    (π : Gal(Ω/F) →* Γ) (hr : ∀ σ, r (π σ) = P.galoisAction ((φ.symm.trans σ).trans φ)) :
    PinnedChart Set.univ r π (sepPin φ P) (sepDatum φ P).weightEquiv := by
  refine ⟨fun i => ⟨i, Set.mem_univ i, fun y => ?_⟩, fun σ y => ?_⟩
  · exact (RootPairing.Equiv.weightEquiv_reflection (sepDatum φ P) i y).symm
  · rw [hr]
    exact (sepDatum_galoisRepresentation φ P σ y).symm

end Langlands.Endoscopy.Weighted.SplittingFieldLift
