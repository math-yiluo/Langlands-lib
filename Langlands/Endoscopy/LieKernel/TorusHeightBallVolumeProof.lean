import Langlands.Endoscopy.LieKernel.TorusHeightBallVolume
import Langlands.Endoscopy.LieKernel.HeightBallCompactCover
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalUniformizerHeightSummability
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSplitCenterCompactRemainder
import Langlands.Representation.Plancherel.SplitComponentLatticeBridge
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof

/-! # Polynomial bounds for the centralizer mass of matrix height balls -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarishChandraSchwartz MeasureTheory
open Plancherel Aubert.General
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped Pointwise

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

set_option maxHeartbeats 800000 in
/-- Every element of a torus is a uniformizer point of the split component
times an element of a fixed compact set. -/
theorem HeightBall.torusCover {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    (hT : IsTorus T.toGrp) (i : S.toGrp ⟶ T.toGrp) (hi : IsSplitComponent i) :
    ∃ C : Set (rationalPoints T.toGrp), IsCompact C ∧
      ∀ t, ∃ y : cocharacterLattice S, ∃ z ∈ C, t = uniformizerPowers i (.ofAdd y) * z := by
  let : IsCommMonObj T.toGrp.X := T.comm
  obtain ⟨B, hB, -, hsplit⟩ :=
    exists_isCompact_rationalSplitCenter_remainder hT.isConnectedReductive_of_fieldSplitting i hi
  have hK : IsCompact (rationalCommonNormKernel T.toGrp : Set (rationalPoints T.toGrp)) :=
    torusNormKernelCompactness F T.toGrp hT
  refine ⟨_, hB.mul hK, fun t => ?_⟩
  obtain ⟨b, hb, _, ⟨a, rfl⟩, ht⟩ := hsplit t (Subgroup.mem_center_iff.mpr fun x => mul_comm x t)
  obtain ⟨y, hy⟩ := RenardCartan.exists_rationalCharacterValuation_map_eq i hi.1.1.1 a
  let u := uniformizerPowers i (.ofAdd y)
  change rationalCharacterValuation T.toGrp u =
    rationalCharacterValuation T.toGrp (rationalPoints.map i a) at hy
  have hz : u⁻¹ * rationalPoints.map i a ∈ rationalCommonNormKernel T.toGrp := by
    rw [← rationalCharacterValuation_ker, MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
  refine ⟨y, b * (u⁻¹ * rationalPoints.map i a), Set.mul_mem_mul hb hz, ?_⟩
  change t = u * (b * (u⁻¹ * rationalPoints.map i a))
  rw [mul_left_comm u, mul_inv_cancel_left, ht]

set_option maxHeartbeats 1200000 in
/-- Bound the Haar mass of a height ball on the regular centralizer
using inverse-power summability on the split-component lattice. -/
theorem torusHeightBallVolume : TorusHeightBallVolumeStatement.{u} := by
  intro F _ _ _ _ _ G _ _ x hx dt _ n _ _ _ ρ hρ
  obtain ⟨-, T, j, hj, hrep⟩ := hx
  have hT := hj.1.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  have : Smooth T.toGrp.X.hom := hT.smooth
  obtain ⟨e, he⟩ := (stabilizerStatement G x).2 j hj.2.1 hrep
  obtain ⟨S, i, hi⟩ := (splitComponentStatement F T.toGrp hT).1
  obtain ⟨C, hC, hcover⟩ := HeightBall.torusCover hj.1 i hi
  let p (y : cocharacterLattice S) := e (uniformizerPowers i (.ofAdd y))
  have hp : ∀ t : torus G x, ∃ y, ∃ z ∈ e '' C, t = p y * z := by
    intro t
    obtain ⟨y, z, hz, heq⟩ := hcover (e.symm t)
    refine ⟨y, e z, ⟨z, hz, rfl⟩, ?_⟩
    simpa only [e.apply_symm_apply, map_mul] using congrArg e heq
  obtain ⟨d, hd⟩ := exists_summable_rationalHeight_uniformizerPowers
    (i ≫ j) hi.1.1.1 (hi.1.1.2.comp hj.2.1) ρ hρ
  let b (t : torus G x) := rationalHeight (F := F) ρ t.val
  have hs : Summable fun y => (1 + b (p y)) ^ (-(d : ℝ)) := by
    apply hd.congr
    intro y
    have hu : (p y).val = uniformizerPowers (i ≫ j) (.ofAdd y) := by
      unfold p
      rw [he]
      simp [uniformizerPowers, rationalPoints.map_apply]
    unfold b
    rw [hu]
  obtain ⟨A, hA, hbound⟩ := HeightBall.volume dt b
    ((continuous_rationalHeight ρ).comp continuous_subtype_val)
    (fun t => rationalHeight_nonneg ρ t.val)
    (fun t z => rationalHeight_mul_le ρ t.val z.val)
    (fun t => rationalHeight_inv ρ t.val) p (hC.image e.continuous) hp d hs
  exact ⟨A, d, hA, hbound⟩

end Langlands.Endoscopy.LieKernel
