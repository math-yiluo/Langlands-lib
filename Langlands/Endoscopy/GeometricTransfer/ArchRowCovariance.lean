import Langlands.Endoscopy.GeometricTransfer.ArchRawMatching
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter

/-! # Independence of representatives and central covariance of archimedean matching rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

theorem self_translate (E : Auxiliary θ φ) (δ : Regular φ) :
    geometricConjugate φ (E.includeCenter 1 * δ.val) δ.val := by
  rw [map_one, one_mul]
  exact ⟨1, SimultaneousTransfer.TwistedSpace.conj_one _ _⟩

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Rational conjugation intertwines the two adjoint maps on the Lie algebra. -/
theorem moving_conj (α : G ≅ G) (x p : rationalPoints G) :
    movingDet (adjointDifferential α ((rationalTwist α).conj x p)) =
      movingDet (adjointDifferential α p) := by
  apply movingDet_congr _ _ (Lie.targetEquiv (G.innerIso x) F)
  intro v
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [Lie.targetEquiv_apply, adjointDifferential, lieKernelTargetLinear_val,
    Category.assoc, ← Grp.comp_hom_hom, adjointAt_conj]

variable [IsAffine G.X.left] (D : SourceData α)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]

omit [IsAffineHom G.X.hom] in
theorem full_conj (p q : Regular α) (x : rationalPoints G)
    (hx : (rationalTwist α).conj x p.val = q.val) (ht : D.Transport p q x)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    sourceOrbital D q f = ((D.ω x)⁻¹ : ℂˣ).val * sourceOrbital D p f := by
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  obtain ⟨q, hq⟩ := q
  change (rationalTwist α).conj x p.val = q at hx
  subst q
  let t : Regular α := ⟨_, hq⟩
  obtain ⟨e, he, hm⟩ := ht
  exact (orbitalCharacter (rationalTwist α) p.val x _ _ le_rfl le_rfl D.dg
    (D.orbit p) (D.orbit t) e he hm D.ω f.val).1

variable [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (N : NormData α θ) (S : StableData E) (b : N.Pairs E → ℂˣ)

omit [LocallyOfFiniteType H.X.hom] [IsAffine H.X.left] in
theorem locus_translate (hb : FactorLaw N D S b) (δ ε : Regular φ) (c : rationalPoints E.C.toGrp)
    (hc : geometricConjugate φ (E.includeCenter c * δ.val) ε.val) :
    N.locus E δ = N.locus E ε := by
  ext p
  have h := hb δ ε c hc 1 p
  rw [SimultaneousTransfer.TwistedSpace.conj_one, map_one, Units.val_one, mul_one] at h
  rw [← NormData.extend_ne_zero_iff b, ← NormData.extend_ne_zero_iff b, h]
  exact (mul_ne_zero_iff_left (Units.ne_zero (S.χ c)⁻¹)).symm

variable [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (M : Neutral D)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (h : SourceConverges D V) (k : StableConverges S W)
  (R R' : ∀ δ : N.rows E, N.Representatives E δ.val)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)

/-- The inverse auxiliary character is the only scalar left after changing source
representatives and translating a target row. -/
theorem row_translate (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
    (δ ε : N.rows E) (c : rationalPoints E.C.toGrp)
    (hc : geometricConjugate φ (E.includeCenter c * δ.val.val) ε.val.val)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    (matching N D M S V W h k R' T b).row ε f =
      ((S.χ c)⁻¹ : ℂˣ).val * (matching N D M S V W h k R T b).row δ f := by
  rw [row_raw, row_raw, mul_left_comm ((S.χ c)⁻¹ : ℂˣ).val,
    Finset.mul_sum (a := ((S.χ c)⁻¹ : ℂˣ).val)]
  congr 1
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (s := (R δ).reps)]
  refine (R δ).classes.sum_congr (R' ε).classes (locus_translate D N S b hb δ.val ε.val c hc) _ _ ?_
  rintro p q ⟨x, _, hx⟩
  have hΔ := hb δ.val ε.val c hc x p.val.val
  rw [hx] at hΔ
  have hr : sourceRoot N q.val = sourceRoot N p.val := by
    unfold sourceRoot
    rw [← hx, moving_conj]
  rw [hΔ, hr, full_conj D V p.val q.val x hx (hd.source _ _ x hx)]
  conv_rhs => rw [← one_mul (_ * _), ← Units.mul_inv (D.ω x)]
  ring

theorem row_independent (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S) (δ : N.rows E) :
    (matching N D M S V W h k R' T b).row δ = (matching N D M S V W h k R T b).row δ := by
  apply LinearMap.ext
  intro f
  simpa using row_translate D V N S b M W h k R R' T hb hd δ δ 1 (self_translate E δ.val) f

/-- The normalized source row, as a linear functional on invariant classes. -/
def rowOnQuotient (δ : N.rows E) : I D M V h →ₗ[ℂ] ℂ :=
  (invariant D M V h).tests.kernel.liftQ ((matching N D M S V W h k R T b).row δ)
    ((matching N D M S V W h k R T b).kernel_le_ker_row δ)

theorem rowOnQuotient_translate (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
    (δ ε : N.rows E) (c : rationalPoints E.C.toGrp)
    (hc : geometricConjugate φ (E.includeCenter c * δ.val.val) ε.val.val) :
    rowOnQuotient D V N S b M W h k R' T ε =
      ((S.χ c)⁻¹ : ℂˣ).val • rowOnQuotient D V N S b M W h k R T δ := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (invariant D M V h).proj_surjective x
  exact row_translate D V N S b M W h k R R' T hb hd δ ε c hc f

theorem eval_transfer (L : I D M V h →ₗ[ℂ] SI S W k T)
    (hl : (matching N D M S V W h k R T b).IsTransfer L) (δ : N.rows E) (x : I D M V h) :
    (stableSpace S W k T).tests.eval δ.val (L x) =
      rowOnQuotient D V N S b M W h k R T δ x := by
  obtain ⟨f, rfl⟩ := (invariant D M V h).proj_surjective x
  exact hl f δ

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
