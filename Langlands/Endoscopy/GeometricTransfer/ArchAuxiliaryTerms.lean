import Langlands.Endoscopy.GeometricTransfer.ArchParabolicContinuity
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryTest

/-! # Continuous parabolic restriction with compact projected support -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u

private theorem continuous_undo_aux {G X : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group X] [TopologicalSpace X] (D : TwistedSpace G G)
    (ht : D.IsTopological) (π : X →* G) (hp : Continuous π) (K : Subgroup X) :
    Continuous fun z : K × G => D.conj (π z.1.val)⁻¹ z.2 := by
  have hc : Continuous fun z : K × G => π z.1.val :=
    hp.comp (continuous_subtype_val.comp continuous_fst)
  exact (SimultaneousTransfer.ParabolicChart.continuous_conj D ht).comp
    (hc.inv.prodMk continuous_snd)

variable {F : Type u} [RCLike F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (P : Transfer.Archimedean.AuxiliaryParabolic E B)
  (S : StableData E) (T : StableData B)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints J)] [ChartedSpace W (rationalPoints N)]

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom] in
private theorem continuous_undo :
    Continuous fun z : P.chart.K × rationalPoints H =>
      (rationalTwist θ).conj (E.project z.1.val)⁻¹ z.2 := by
  have ht : (rationalTwist θ).IsTopological := TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv θ
      continuous_toFun := continuous_rationalPointMap F θ.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F θ.inv.hom.hom }
  have hp : Continuous E.project := continuous_rationalPointMap F E.π.hom.hom
  exact continuous_undo_aux (rationalTwist θ) ht E.project hp P.chart.K

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom] in
private theorem undo_apply (m : rationalPoints N) (u : P.chart.U) (k : P.chart.K) :
    (rationalTwist θ).conj (E.project k.val)⁻¹
      (E.project ((rationalTwist φ).conj k.val ((rationalTwist φ).right (P.chart.j m) u.val))) =
    (rationalTwist θ).right (P.down (B.project m)) (E.project u.val) := by
  rw [E.project_conj, SimultaneousTransfer.ParabolicChart.conj_inv_conj, E.project_right, P.project]

omit [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom] in
/-- Absolute convergence on the upstairs product follows from compact support downstairs. -/
theorem integrable_auxTerm (f : (aux S V).tests) (y : rationalPoints N) :
    Integrable (fun z : P.chart.U × P.chart.K => ((1 : rationalPoints J →* ℂˣ) z.2.val : ℂ) *
      f.val ((rationalTwist φ).conj z.2.val ((rationalTwist φ).right (P.chart.j y) z.1.val)))
        (P.chart.du.prod P.chart.dk) := by
  let _ := rationalPoint_t2Space F J
  let _ := rationalPoint_t2Space F H
  have hw : Continuous fun k : P.chart.K => ((1 : rationalPoints J →* ℂˣ) k.val : ℂ) := by
    change Continuous (fun _ : P.chart.K => (1 : ℂ))
    exact continuous_const
  exact integrable_parabolic P.chart E.project B.project _ P.product _ (continuous_undo P)
    (undo_apply P) _ hw f.val f.property.1.continuous (toAux S V f).property.2.2 y

/-- The formula and normalized stable comparison without any topological claim on the map. -/
structure AuxTerm where
  map : auxiliaryTests S V →ₗ[ℂ] auxiliaryTests T W
  formula : ∀ g, (map g).val = P.chart.constant 1 g.val
  compare : P.chart.Iwasawa S.dg T.dg → ∀ q p R L, P.Common S T q p R L →
    ∀ g, (targetRoot p : ℂ) * stableOrbitalIntegral T p L (map g) =
      (targetRoot q : ℂ) * stableOrbitalIntegral S q R g

namespace AuxTerm
variable {P S T V W} (A : AuxTerm P S T V W)
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints N)]

/-- Continuous test integral for the projected-support topologies. -/
def raw :
    letI := (aux S V).topology
    letI := (aux T W).topology
    (aux S V).tests →L[ℂ] (aux T W).tests := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := rationalPoint_locallyCompactSpace F N
  let _ := rationalPoint_locallyCompactSpace F M
  let _ := rationalPoint_t2Space F H
  let _ := rationalPoint_t2Space F M
  refine (aux S V).integralOperator (aux T W)
    (ArchTest.auxiliary_complete V E.includeCenter S.χ E.continuous_project)
    (ArchTest.auxiliary_complete W B.includeCenter T.χ B.continuous_project)
    (CompactExhaustion.choice _) (P.chart.du.prod P.chart.dk)
    (fun y => (P.chart.root y : ℂ))
    (fun _ z => ((1 : rationalPoints J →* ℂˣ) z.2.val : ℂ))
    (fun y z => (rationalTwist φ).conj z.2.val ((rationalTwist φ).right (P.chart.j y) z.1.val))
    (fun y f => integrable_auxTerm P S V f y) ?_
  intro f
  change P.chart.constant 1 (toAux S V f).val ∈ (aux T W).tests
  rw [aux_eq, ← A.formula]
  exact (A.map _).property

theorem toAux_raw (f : (aux S V).tests) :
    toAux T W (A.raw f) = A.map (toAux S V f) := by
  apply Subtype.ext
  exact (A.formula (toAux S V f)).symm

variable [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]

/-- Extract the test-level map for a smooth chart with matching central characters. -/
def ofSmooth (ha : AuxiliaryParabolicStatement.{u}) (ho : OrbitalStatement.{u})
    (hp : Transfer.Archimedean.ParabolicStatement.{u})
    (hc : T.χ = S.χ.comp (rationalPoints.map (CommGroupScheme.groupHom P.center.hom)))
    (hr : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun y => (P.chart.root y : ℂ)))
    (hj : ContMDiff (𝓘(ℝ, W).prod (𝓘(ℝ, V).prod 𝓘(ℝ, V))) 𝓘(ℝ, V) ∞
      (fun z : rationalPoints N × rationalPoints J × rationalPoints J =>
        (rationalTwist φ).conj z.2.2 ((rationalTwist φ).right (P.chart.j z.1) z.2.1))) :
    AuxTerm P S T V W := by
  have h := ha ho hp H J M N V W θ φ σ ψ E B P S T hc hr hj
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- Compare the normalized stable forms on auxiliary tests at a common pair. -/
theorem evaluation (hi : P.chart.Iwasawa S.dg T.dg)
    (hs : StableConverges S V) (ht : StableConverges T W)
    (R : ∀ q : Regular φ, StableRepresentatives φ q)
    (L : ∀ p : Regular ψ, StableRepresentatives ψ p)
    (q : Regular φ) (p : Regular ψ) (hc : P.Common S T q p (R q) (L p))
    (hsq : ∀ x ∈ (R q).reps,
      Real.sqrt (absF (movingDet (adjointDifferential θ (E.project x.val)))) = targetRoot q)
    (htp : ∀ x ∈ (L p).reps,
      Real.sqrt (absF (movingDet (adjointDifferential σ (B.project x.val)))) = targetRoot p)
    (f : (aux S V).tests) :
    stable T W ht L p (A.raw f) = stable S V hs R q f := by
  rw [stable_apply T W ht L p _ htp, stable_apply S V hs R q _ hsq, A.toAux_raw]
  exact A.compare hi q p (R q) (L p) hc (toAux S V f)

end AuxTerm
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
