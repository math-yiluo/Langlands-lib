import Langlands.Endoscopy.GeometricTransfer.ArchNormSmooth
import Langlands.Endoscopy.GeometricTransfer.ArchClassFiber
import Langlands.GroupScheme.AffineLinearEmbeddingProof

/-! # Parameters and semisimple fibers for geometric transfer -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.GeometricNorm
open Langlands.GroupScheme SimultaneousTransfer ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (N : NormData α θ) (E : Auxiliary θ φ)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
  (hθ : FiniteGeometricOuterOrder θ)
  (R : ∀ x, TwistedSemisimple α x → OrbitRepresentatives α (geometricClass α x))
  (D : TwistedTrace.Coordinates α) (e : TwistedTrace.Embedding F)
  (A : TwistedTrace.Coordinates θ) {n : ℕ}
  (σ : MatrixRepresentation (geometricGroup H) (Fin n)) (hσ : IsClosedSubgroup σ)

/-- A single norm parameter system for all geometric source classes. -/
def parameters : Parameters N E V W (Fin D.size → ℂ) (Space A n) where
  src := D.complexValue e
  tgt := targetValue e N A σ
  norm := normMap D e N A σ hθ hσ
  smooth_src := D.smooth e V (MonoidHom.id _) continuous_id
  continuous_tgt := continuous_targetValue e N A σ
  smooth_tgt := smooth_targetValue e N A σ W E.project E.continuous_project
  continuous_norm := (normMap D e N A σ hθ hσ).continuous
  invariant_src _ _ := D.complexValue_geometric e
    ((StableRepresentatives.geometricConjugate_iff _ _ _).mpr
      ⟨_, (StableRepresentatives.conj_ext _ _ _).symm⟩)
  invariant_tgt _ _ := targetValue_geometric e N A σ
    ((StableRepresentatives.geometricConjugate_iff _ _ _).mpr
      ⟨_, (StableRepresentatives.conj_ext _ _ _).symm⟩)
  stable_tgt _ _ h := targetValue_geometric e N A σ (E.geometric_project h)
  norm_locus _ p h := (D.atGeometric_rational e p.val).symm.trans
    (norm_related D e N A σ hθ hσ h.2.2).symm
  finite_src := D.finite_src e hG ha R

/-- A closed geometric class need not meet the rational source. -/
def classFiber (hH : IsConnectedReductive H) (p : rationalPoints (geometricGroup G))
    (hp : TwistedTrace.ClosedOrbit (geometricTwist α) p) :
    (parameters N E V W hG ha hθ R D e A σ hσ).ClassFiber (source α p) (target N p) where
  value := D.atGeometric e p
  source := D.complexValue_jordan e hG
  target := targetValue_jordan e N A σ hH
  source_iff s := ⟨fun h => ⟨h.1, (complex_mem_source p hG ha hp D e h.1).mp h⟩,
    fun h => (complex_mem_source p hG ha hp D e h.1).mpr h.2⟩
  target_iff t := ⟨fun h => ⟨h.1, (norm_target D e N A σ hθ hσ ha hp h.1).mp h⟩,
    fun h => (norm_target D e N A σ hθ hσ ha hp h.1).mpr h.2⟩
  finite := by
    apply (finite_targetValue e N A σ ha p).subset
    rintro _ ⟨hw, t, ht, rfl⟩
    exact ⟨t, (norm_target D e N A σ hθ hσ ha hp ht).mpr hw, rfl⟩
  classes t u ht hu := by
    refine ⟨fun h => (targetValue_geometric e N A σ h).symm, fun h => ?_⟩
    apply (A.eq_iff hH hθ ht hu).mp
    apply (A.complexValue_eq e).mp
    rw [← targetValue_fst e N A σ t, ← targetValue_fst e N A σ u]
    exact congrArg Prod.fst h

include ha hθ R in
/-- Existence with the coordinate systems and the closed representation chosen internally. -/
theorem exists_parameters (hH : IsConnectedReductive H) :
    ∃ (n : ℕ) (C : Parameters N E V W (Fin (TwistedTrace.coordinates hG α).size → ℂ)
        (Space (TwistedTrace.coordinates hH θ) n)),
      ∀ p, TwistedTrace.ClosedOrbit (geometricTwist α) p →
        Nonempty (C.ClassFiber (source α p) (target N p)) := by
  have := hH.baseChange_toAlgebraicClosure.smooth
  obtain ⟨m, ρ, hρ⟩ := affineLinearEmbeddingStatement _ (geometricGroup H)
    inferInstance inferInstance
  let D' := TwistedTrace.coordinates hG α
  let A' := TwistedTrace.coordinates hH θ
  let e' := TwistedTrace.embedding F
  exact ⟨m, parameters N E V W hG ha hθ R D' e' A' ρ hρ, fun p hp =>
    ⟨classFiber N E V W hG ha hθ R D' e' A' ρ hρ hH p hp⟩⟩

end Langlands.Endoscopy.GeometricTransfer.GeometricNorm
