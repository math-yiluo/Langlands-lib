import Langlands.Endoscopy.GeometricTransfer.ArchMatching
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence

/-! # Raw matching and normalized rows at archimedean places -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

omit [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- The upstairs discriminant cannot vanish on any of the regular auxiliary indices. -/
theorem target_pos (E : Auxiliary θ φ) (δ : Regular φ) : 0 < targetRoot δ := by
  have hn := δ.property.some.semisimple.movingDet_ne_zero E.upstairs.isConnectedReductive
    E.innerUp.finiteGeometricOuterOrder
  exact Real.sqrt_pos.mpr (pow_pos (norm_pos_iff.mpr hn) _)

variable [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  (N : NormData α θ) (D : SourceData α) (M : Neutral D) (S : StableData E)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (h : SourceConverges D V) (k : StableConverges S W)
  (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (T : ∀ p : Regular φ, StableRepresentatives φ p) (b : N.Pairs E → ℂˣ)

omit [LocallyOfFiniteType H.X.hom] [IsAffine H.X.left]
  [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom] [IsAffine J.X.left]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] in
theorem source_pos (p : Regular α) (D : SourceData α) : 0 < sourceRoot N p := by
  have hn := p.property.some.semisimple.movingDet_ne_zero D.reductive D.finiteOrder
  exact Real.sqrt_pos.mpr (div_pos (pow_pos (norm_pos_iff.mpr hn) _) (twistDet_pos N))

/-- Cancel the target root against each raw factor before multiplying by the twist determinant. -/
theorem row_transferSum (δ : N.rows E) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (matching N D M S V W h k R T b).row δ f =
      twistDet N * ((targetRoot δ.val : ℂ) * transferSum N D b δ.val (R δ) f) := by
  rw [row_raw, transferSum, Finset.mul_sum (a := (targetRoot δ.val : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hn := Complex.ofReal_ne_zero.mpr (target_pos E δ.val).ne'
  rw [rawFactor, ← mul_assoc (targetRoot δ.val : ℂ), mul_left_comm (targetRoot δ.val : ℂ),
    mul_div_cancel₀ _ hn, mul_assoc]

/-- Equivalence for the chosen representatives, with the scaled auxiliary test. -/
theorem row_iff (δ : N.rows E) (hd : ∀ q ∈ (T δ.val).reps,
      Real.sqrt (absF (movingDet (adjointDifferential θ (E.project q.val)))) = targetRoot δ.val)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : (aux S W).tests) :
    stable S W k T δ.val (twistDet N • g) = (matching N D M S V W h k R T b).row δ f ↔
      stableOrbitalIntegral S δ.val (T δ.val) (toAux S W g) = transferSum N D b δ.val (R δ) f := by
  rw [map_smul, smul_eq_mul, row_transferSum, stable_apply S W k T δ.val g hd,
    mul_right_inj' (twistDet_ne_zero N),
    mul_right_inj' (Complex.ofReal_ne_zero.mpr (target_pos E δ.val).ne')]

/-- A raw match supplies a normalized match for any selection of representatives with
matching discriminants. -/
theorem of_raw_match (hd : SameRoots (E := E) N T)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : (aux S W).tests)
    (hg : Matches N D S b f (toAux S W g)) (δ : N.rows E) :
    stable S W k T δ.val (twistDet N • g) = (matching N D M S V W h k R T b).row δ f :=
  (row_iff N D M S V W h k R T b δ (hd δ) f g).mpr ((hg.2 δ).2.2 (R δ) (T δ.val))

theorem exists_of_raw (hd : SameRoots (E := E) N T)
    (hex : ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
      ∃ g : auxiliaryTests S W, Matches N D S b f g) :
    (matching N D M S V W h k R T b).ExistsMatches := by
  intro f
  obtain ⟨g, hg⟩ := hex f
  let g' : (aux S W).tests := ⟨g.val, (aux_eq S W).symm ▸ g.property⟩
  exact ⟨twistDet N • g', of_raw_match N D M S V W h k R T b hd f g' hg⟩

variable (hd : SameRoots (E := E) N T)
  (hex : ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
    ∃ g : auxiliaryTests S W, Matches N D S b f g)
  (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hr : Dense (N.rows E))

/-- The linear map on orbital quotients determined by raw matching in fixed measures. -/
def transferOfRaw : I D M V h →ₗ[ℂ] SI S W k T :=
  (unique_transfer N D M S V W h k R T b
    (exists_of_raw N D M S V W h k R T b hd hex) hc hr).exists.choose

theorem transferOfRaw_isTransfer :
    (matching N D M S V W h k R T b).IsTransfer
      (transferOfRaw N D M S V W h k R T b hd hex hc hr) :=
  (unique_transfer N D M S V W h k R T b
    (exists_of_raw N D M S V W h k R T b hd hex) hc hr).exists.choose_spec

theorem transferOfRaw_apply
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : (aux S W).tests)
    (hg : Matches N D S b f (toAux S W g)) :
    transferOfRaw N D M S V W h k R T b hd hex hc hr ((invariant D M V h).proj f) =
      (stableSpace S W k T).proj (twistDet N • g) := by
  apply (determines N D M S V W h k R T b hc hr).eq_of_eval_eq
  intro δ
  exact (transferOfRaw_isTransfer N D M S V W h k R T b hd hex hc hr f δ).trans
    (of_raw_match N D M S V W h k R T b hd f g hg δ).symm

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
