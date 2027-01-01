import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveLevi
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.RelativeSelfNormalizerProof
import Langlands.GroupScheme.Rational.ParabolicSplitTorusConjugacyReduction
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Endoscopy.MW.ParabolicProof

/-! # Realization of a pointwise stable parabolic with the prescribed origin coset -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open private MW.LeviSpace.invariant from Langlands.Endoscopy.MW.LeviCentralizerProof
open private Generation.Support.coordinates from Langlands.Stabilization.Local.WeightedPadic.PrimitiveLevi
open private TraceCriterion.EllipticRealization.measured from
  Langlands.Stabilization.Local.WeightedPadic.EllipticLeviProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : SourceSpace F}

local notation "L₀" => rationalPoints L.G
local notation "β₀" => rationalPoints.mapEquiv L.α

open SubgroupFunctor in
/-- Rational stability suffices for the scheme normalizer. -/
private theorem stable_pair (P : MW.ParabolicPair L.G) (y : L₀)
    (h : ∀ m, y * β₀ m * y⁻¹ ∈ pointImage P.i ↔ m ∈ pointImage P.i) :
    y ∈ P.parabolicPoints L.α (Over.mk (𝟙 _)) := by
  let e := adjointAt L.α y
  have : Smooth P.P.X.hom := P.parabolic.smooth
  have : IsClosedImmersion P.i.hom.hom.left := P.parabolic.isClosedSubgroup
  have : IsAffineHom P.P.X.hom := by rw [← Over.w P.i.hom.hom]; infer_instance
  have : ConnectedSpace P.P.X.left :=
    P.parabolic.connectedSpace_of_parabolicDynamic parabolicDynamic dynamicConnected P.reductive
  have he (m : L₀) : rationalPoints.mapEquiv e m = y * β₀ m * y⁻¹ := by
    change m ≫ (adjointAt L.α y).hom.hom.hom = _
    rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      constantPoint_self]
    rfl
  have hpt : (range P.i).carrier (Over.mk (𝟙 _)) =
      (range (P.i ≫ e.hom)).carrier (Over.mk (𝟙 _)) := by
    ext m
    obtain ⟨g, rfl⟩ := (rationalPoints.mapEquiv e).surjective m
    change rationalPoints.mapEquiv e g ∈ pointImage P.i ↔
      g ≫ e.hom.hom.hom ∈ (range (P.i ≫ e.hom)).carrier (Over.mk (𝟙 _))
    rw [mem_range_comp_iso_iff, he]
    exact h g
  have hs : range P.i = range (P.i ≫ e.hom) := le_antisymm
    (range_le_of_localField_points (P.parabolic.isClosedSubgroup.comp_iso e) hpt.le)
    (range_le_of_localField_points P.parabolic.isClosedSubgroup hpt.ge)
  apply (MW.ParabolicPair.twistedNormalizer_base_iff _ y).mpr
  intro T m
  exact (show m ≫ e.hom.hom.hom ∈ (range P.i).carrier T ↔ _ by
    conv_lhs => rw [hs]
    exact mem_range_comp_iso_iff P.i e m)

private theorem fixed_pair [CharZero F] (A : MW.LeviSpace L.α) :
    letI := A.levi.isConnectedReductive.isAffineHom
    ∃ (H : SourceSpace F) (Q : SourceLevi L H), Lie.dimension H.G = Lie.dimension A.M ∧
      parabolic Q = pointImage A.i ∧ Q.L.z = A.origin.z := by
  have := A.levi.isConnectedReductive.isAffineHom
  have := A.levi.isConnectedReductive.smooth
  have : IsAffine A.M.X.left := isAffine_of_isAffineHom A.M.X.hom
  obtain ⟨ψ, -, hf, hp⟩ := MW.LeviSpace.invariant A (A.outerOrder L.D.finiteOrder)
  let χ := ψ ≫ A.m
  have hm : SubgroupFunctor.range A.m = Dynamic.centralizer χ :=
    (A.levi.centralizer_eq_of_dynamicParabolic A.reductive ψ hp).symm
  have hχ : χ ≫ (adjointAt L.α A.origin.z).hom = χ := by
    have he : A.origin.actM.hom ≫ A.m = A.m ≫ (adjointAt L.α A.origin.z).hom := by
      rw [MW.ParabolicPair.m, ← Category.assoc, A.origin.restrictM, Category.assoc,
        A.origin.restrictP, Category.assoc]
    rw [show χ = ψ ≫ A.m from rfl, Category.assoc, ← he, ← Category.assoc, hf]
  obtain ⟨C,hC,hP,-,hi⟩ := Generation.Support.coordinates A χ hp hm hχ
    L.D.finiteOrder L.D.dg Measure.haar
  obtain ⟨D,d,hD⟩ := TraceCriterion.EllipticRealization.measured L C hi
  let H : SourceSpace F := { G := A.M, α := A.origin.actM, D := D, d := d }
  refine ⟨H,⟨C,hD⟩,rfl,?_,hC⟩
  exact congrArg (fun B : SubgroupFunctor L.G => B.carrier (Over.mk (𝟙 _)))
    (hP.trans hp.2.symm)

/-- The chosen origin lies in the requested coset. The dimension is that of
the given Levi subgroup, even if its origin had to be adjusted. -/
theorem chart_of_stable [CharZero F] (P : MW.ParabolicPair L.G) (y : L₀)
    (h : ∀ m, y * β₀ m * y⁻¹ ∈ pointImage P.i ↔ m ∈ pointImage P.i) :
    letI := P.levi.isConnectedReductive.isAffineHom
    ∃ (H : SourceSpace F) (Q : SourceLevi L H), Lie.dimension H.G = Lie.dimension P.M ∧
      parabolic Q = pointImage P.i ∧ Q.L.z * y⁻¹ ∈ pointImage P.i := by
  have := P.levi.isConnectedReductive.isAffineHom
  have hy := stable_pair (L := L) P y h
  obtain ⟨o⟩ := P.exists_origin_of_parabolic (θ := L.α) ⟨y, hy⟩
  have ho := (P.parabolic_iff o y).mp hy
  rw [constantPoint_self] at ho
  obtain ⟨H,Q,hM,hP,hz⟩ := fixed_pair (L := L) ⟨P,o⟩
  refine ⟨H,Q,hM,hP,?_⟩
  change Q.L.z = o.z at hz
  rw [hz]
  simpa only [mul_inv_rev, inv_inv] using (pointImage P.i).inv_mem ho

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
