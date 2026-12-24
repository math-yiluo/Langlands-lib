import Langlands.Endoscopy.GeometricTransfer.ArchCentralTranslation

/-! # Translation of archimedean matching rows by a central pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
open Langlands.Analysis Langlands.GroupScheme
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open CentralTranslation (regular)

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (N : NormData α θ) (b : N.Pairs E → ℂˣ)
  (z : centralPoints G) (w : centralPoints J) (a : ℂˣ)

/-- The strong rows translate, the loci correspond, and the factor is multiplied by `a`. -/
structure Compatible : Prop where
  strong : ∀ δ ∈ N.rows E, regular φ w δ ∈ N.rows E
  locus : ∀ δ ∈ N.rows E, ∀ p, z.val * p ∈ N.locus E (regular φ w δ) ↔ p ∈ N.locus E δ
  factor : ∀ x y : N.Pairs E, y.val = (regular φ w x.val.1, z.val * x.val.2) → b y = a * b x

/-- Invariance of the bifactor determines a multiplier, including for empty loci. -/
theorem exists_compatible
    (hs : ∀ δ ∈ N.rows E, regular φ w δ ∈ N.rows E)
    (hl : ∀ δ ∈ N.rows E, ∀ p, z.val * p ∈ N.locus E (regular φ w δ) ↔ p ∈ N.locus E δ)
    (hr : ∀ x y r s : N.Pairs E,
      y.val = (regular φ w x.val.1, z.val * x.val.2) →
      s.val = (regular φ w r.val.1, z.val * r.val.2) → b y * (b s)⁻¹ = b x * (b r)⁻¹) :
    ∃ a, Compatible N b z w a := by
  by_cases hn : Nonempty (N.Pairs E)
  · obtain ⟨r⟩ := hn
    let s : N.Pairs E := ⟨(regular φ w r.val.1, z.val * r.val.2), (hl _ r.property.1 _).mpr r.property⟩
    refine ⟨b s * (b r)⁻¹, hs, hl, ?_⟩
    intro x y hy
    calc
      b y = (b y * (b s)⁻¹) * b s := (inv_mul_cancel_right _ _).symm
      _ = _ := by rw [hr x y r s hy rfl]; ac_rfl
  · exact ⟨1, hs, hl, fun x => (hn ⟨x⟩).elim⟩

namespace Compatible
variable {N b z w a} (h : Compatible N b z w a)

def row (δ : N.rows E) : N.rows E := ⟨_, h.strong δ.val δ.property⟩

def pair (x : N.Pairs E) : N.Pairs E :=
  ⟨(regular φ w x.val.1, z.val * x.val.2), (h.locus _ x.property.1 _).mpr x.property⟩

theorem scalar_eq (x : N.Pairs E) : a = b (h.pair x) * (b x)⁻¹ := by
  rw [h.factor x (h.pair x) rfl, mul_inv_cancel_right]

theorem extended (δ : N.rows E) (p : rationalPoints G) :
    N.extend E b (h.row δ).val (z.val * p) = (a : ℂ) * N.extend E b δ.val p := by
  classical
  have he : z.val * p ∈ N.locus E (h.row δ).val ↔ p ∈ N.locus E δ.val := h.locus _ δ.property p
  by_cases hp : p ∈ N.locus E δ.val
  · simp only [NormData.extend, dite_eq_left hp, dite_eq_left (he.mpr hp)]
    let x : N.Pairs E := ⟨(δ.val, p), hp⟩
    exact congrArg Units.val (h.factor x (h.pair x) rfl)
  · simp only [NormData.extend, dite_eq_right hp, dite_eq_right (mt he.mp hp), mul_zero]

/-- Translate the specified representatives without changing any orbit choices. -/
def translateReps (δ : N.rows E) (R : N.Representatives E δ.val) :
    N.Representatives E (h.row δ).val where
  reps := R.reps.map (regular α z)
  classes := by
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact (h.locus _ δ.property _).mpr (R.classes.mem ⟨p, hp⟩)
    · intro y hy
      have hy' : z.val⁻¹ * y ∈ N.locus E δ.val := by
        apply (h.locus _ δ.property _).mp
        rw [mul_inv_cancel_left]
        exact hy
      obtain ⟨p, g, hg, he⟩ := R.classes.covers _ hy'
      refine ⟨⟨_, Finset.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩, g, hg, ?_⟩
      change (rationalTwist α).conj g (z.val * p.val.val) = y
      rw [rationalTwist_conj_mul α z.property, he, mul_inv_cancel_left]
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨g, hg, he⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hq
      change (rationalTwist α).conj g (z.val * x.val) = z.val * y.val at he
      rw [rationalTwist_conj_mul α z.property] at he
      have e := R.classes.separates ⟨x, hx⟩ ⟨y, hy⟩ ⟨g, hg, mul_left_cancel he⟩
      exact Subtype.ext (congrArg (regular α z) (congrArg Subtype.val e))

variable [IsAffineHom J.X.hom] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]

theorem rawFactor_pull (δ : N.rows E) (p : Regular α) :
    rawFactor N b (h.row δ).val (regular α z p) = (a : ℂ) * rawFactor N b δ.val p := by
  have hs : sourceRoot N (regular α z p) = sourceRoot N p := by
    unfold sourceRoot adjointDifferential
    rw [adjoint_pull]
  change N.extend E b (h.row δ).val (z.val * p.val) *
    ((sourceRoot N (regular α z p) : ℂ) / (targetRoot (regular φ w δ.val) : ℂ)) = _
  rw [extended, hs, root_pull, mul_assoc]
  rfl

variable [IsAffine G.X.left] (D : SourceData α)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]

theorem transferSum_pull (hz : Aligned D.toMeasures z) (δ : N.rows E)
    (R : N.Representatives E δ.val) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    transferSum N D b (h.row δ).val (h.translateReps δ R) f =
      (a : ℂ) * transferSum N D b δ.val R (pull V z f) := by
  rw [transferSum, transferSum, Finset.mul_sum]
  change (∑ q ∈ R.reps.map (regular α z), rawFactor N b (h.row δ).val q * sourceOrbital D q f) = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h.rawFactor_pull, sourceOrbital_pull D V hz, mul_assoc]

variable [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
  (M : Neutral D) (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (d : SourceConverges D V) (k : StableConverges S W)
  (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (T : ∀ δ : Regular φ, StableRepresentatives φ δ)

/-- The normalized identity allows independent representatives at the translated row. -/
theorem row_pull (hz : Aligned D.toMeasures z) (hb : FactorLaw N D S b)
    (hd : CompatibleMeasures N D S) (δ : N.rows E)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (matching N D M S V W d k R T b).row (h.row δ) f =
      (a : ℂ) * (matching N D M S V W d k R T b).row δ (pull V z f) := by
  classical
  let R' := Function.update R (h.row δ) (h.translateReps δ (R δ))
  have he : R' (h.row δ) = h.translateReps δ (R δ) := Function.update_self _ _ _
  rw [row_independent D V N S b M W d k R' R T hb hd (h.row δ),
    row_transferSum, row_transferSum, he, h.transferSum_pull D V hz δ]
  change twistDet N * ((targetRoot (regular φ w δ.val) : ℂ) * _) = _
  rw [root_pull]
  ring

end Compatible
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
