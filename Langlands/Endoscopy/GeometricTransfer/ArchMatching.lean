import Langlands.Endoscopy.GeometricTransfer.ArchQuotients
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # The archimedean transfer row and its local support -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (N : NormData α θ)

/-- The scalar converting the two discriminant conventions in fixed Haar coordinates. -/
def twistDet : ℂ := absF N.det

def twistRoot : ℂ := Real.sqrt (absF N.det)

theorem twistDet_pos : 0 < absF N.det := pow_pos (norm_pos_iff.mpr N.nonzero) _

theorem twistDet_ne_zero : twistDet N ≠ 0 := Complex.ofReal_ne_zero.mpr (twistDet_pos N).ne'

section Roots
variable [LocallyOfFiniteType G.X.hom]

/-- Shelstad removes the moving torus on the source. Multiplication by the absolute
pinned determinant converts the resulting inverse square root to a square root. -/
theorem sourceRoot_conversion (p : Regular α) :
    twistDet N * (sourceRoot N p : ℂ) = twistRoot N * (targetRoot p : ℂ) := by
  unfold twistDet sourceRoot twistRoot targetRoot
  rw [Real.sqrt_div' _ (twistDet_pos N).le, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr (twistDet_pos N)).ne',
    mul_right_comm (Real.sqrt _), Real.mul_self_sqrt (twistDet_pos N).le]

end Roots

variable [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (D : SourceData α) (M : Neutral D) (S : StableData E)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (h : SourceConverges D V) (k : StableConverges S W)
  (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (T : ∀ p : Regular φ, StableRepresentatives φ p) (b : N.Pairs E → ℂˣ)

/-- The MW coefficients on the quotient by connected-centralizer orbital integrals. -/
def coeff (δ : N.rows E) : Regular α →₀ ℂ :=
  ∑ p ∈ (R δ).reps, Finsupp.single p
    (twistRoot N * N.extend E b δ.val p.val * (index D M p : ℂ)⁻¹)

def matching : Matching (invariant D M V h).tests (stableSpace S W k T).tests where
  regular := N.rows E
  coeff := coeff N D M R b

theorem row_apply (δ : N.rows E) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (matching N D M S V W h k R T b).row δ f = twistRoot N *
      ∑ p ∈ (R δ).reps, N.extend E b δ.val p.val * ((index D M p : ℂ)⁻¹ * source D M V h p f) := by
  change (ArchTest.source 𝓘(ℝ, V) (rationalPoints G)).tests at f
  change Finsupp.linearCombination ℂ (source D M V h) (coeff N D M R b δ) f = _
  rw [coeff, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]

theorem row_raw (δ : N.rows E) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (matching N D M S V W h k R T b).row δ f = twistDet N *
      ∑ p ∈ (R δ).reps, N.extend E b δ.val p.val * ((sourceRoot N p : ℂ) * sourceOrbital D p f) := by
  rw [row_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inv_index_source, mul_left_comm (twistRoot N), mul_left_comm (twistDet N),
    ← mul_assoc (twistDet N), sourceRoot_conversion, mul_assoc (twistRoot N)]

section Compare
variable [IsAffineHom J.X.hom]

/-- The geometric discriminant comparison required for the stable row. -/
def SameRoots : Prop := ∀ δ : N.rows E, ∀ q ∈ (T δ.val).reps,
  Real.sqrt (absF (movingDet (adjointDifferential θ (E.project q.val)))) = targetRoot δ.val

theorem matches_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hm : Transfer.Archimedean.MatchingStatement.{u}) (hb : FactorLaw N D S b)
    (hc : CompatibleMeasures N D S) (hd : SameRoots (E := E) N T)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : (aux S W).tests) :
    Matches N D S b f (toAux S W g) ↔ ∀ δ : N.rows E,
      stable S W k T δ.val (twistDet N • g) = (matching N D M S V W h k R T b).row δ f := by
  have hr := ((hm G H J V W α θ φ N D E S).2.2.2.2 b hb hc f (toAux S W g)).2 R
    (fun δ => T δ.val)
  rw [hr]
  apply forall_congr'
  intro δ
  rw [map_smul, smul_eq_mul, stable_apply S W k T δ.val g (hd δ), row_raw,
    mul_right_inj' (twistDet_ne_zero N)]

/-- Existence in the raw coordinates yields existence of all the MW rows simultaneously
for this datum. The choice of matching test is allowed to depend on the source test. -/
theorem exists_matches [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hm : Transfer.Archimedean.MatchingStatement.{u}) (hb : FactorLaw N D S b)
    (hc : CompatibleMeasures N D S) (hd : SameRoots (E := E) N T)
    (hex : ∀ f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G),
      ∃ g : auxiliaryTests S W, Matches N D S b f g) :
    (matching N D M S V W h k R T b).ExistsMatches := by
  intro f
  obtain ⟨g, hg⟩ := hex f
  let g' : (aux S W).tests := ⟨g.val, (aux_eq S W).symm ▸ g.property⟩
  exact ⟨twistDet N • g', (matches_iff N D M S V W h k R T b hm hb hc hd f g').mp hg⟩

end Compare

/-- Global stable determination follows from density and continuity of regular orbital functions. -/
theorem determines (hc : ∀ g, Continuous (fun p => stable S W k T p g))
    (hd : Dense (N.rows E)) : (matching N D M S V W h k R T b).Determines := by
  intro g hg
  have hz : N.rows E ⊆ {p | stable S W k T p g = 0} := fun p hp => hg ⟨p, hp⟩
  exact (Submodule.mem_iInf _).mpr fun p =>
    closure_minimal hz (isClosed_eq (hc g) continuous_const) (hd p)

theorem unique_transfer (hex : (matching N D M S V W h k R T b).ExistsMatches)
    (hc : ∀ g, Continuous (fun p => stable S W k T p g)) (hd : Dense (N.rows E)) :
    ∃! t : I D M V h →ₗ[ℂ] SI S W k T, (matching N D M S V W h k R T b).IsTransfer t :=
  transferDescent _ _ _ hex (determines N D M S V W h k R T b hc hd)

omit [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType J.X.hom] in
/-- Only matching points can be in the support of a row. -/
theorem mem_locus (δ : N.rows E) (p : Regular α) (hp : p ∈ (coeff N D M R b δ).support) :
    p.val ∈ N.locus E δ.val := by
  suffices hmem : p ∈ (R δ).reps from (R δ).classes.mem ⟨p, hmem⟩
  by_contra hn
  apply Finsupp.mem_support_iff.mp hp
  rw [coeff, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun _ hq => Finsupp.single_eq_of_ne (by rintro rfl; exact hn hq)

/-- Nearness of matching rows from a continuous norm on parameters, with the target
support mapping into the prescribed source support. -/
theorem rows_near {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (r : Regular α → P) (s : Regular φ → Q) (X : Set P) (Y : Set Q)
    (n : Q → P) (hn : Continuous n) (hXY : MapsTo n Y X)
    (hr : ∀ (δ : Regular φ) (p : Regular α), p.val ∈ N.locus E δ → r p = n (s δ)) :
    RowsNear (matching N D M S V W h k R T b) (near r X) (near s Y) := by
  intro U hU
  obtain ⟨L, hL, hLU⟩ := mem_comap.mp hU
  have ht : n ⁻¹' L ∈ 𝓝ˢ Y := mem_nhdsSet_iff_forall.mpr fun y hy =>
    (hn.tendsto y) (mem_nhdsSet_iff_forall.mp hL _ (hXY hy))
  refine mem_comap.mpr ⟨n ⁻¹' L, ht, ?_⟩
  intro δ hδ hd p hp
  apply hLU
  change r p ∈ L
  rw [hr δ p (mem_locus N D M R b ⟨δ, hd⟩ p hp)]
  exact hδ

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
