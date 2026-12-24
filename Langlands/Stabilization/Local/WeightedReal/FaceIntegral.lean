import Langlands.Stabilization.Local.WeightedReal.HeightFamily
import Langlands.Endoscopy.Weighted.TwistedWeightLimitProof
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Arthur's original face terms on the common centralizer quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RealJData

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a)

/-- The original Levi sum inside the face, evaluated at the heights of `g`. -/
def arthurFaceWeight (p : rationalPoints M) (H : a) (Q : Finset E) (g : rationalPoints G) : ℂ :=
  let U := leviRoots R Q
  ∑ L ∈ leviSpaces U a, leviCorrection U a L ((X.correction p).arthurFamily H) *
    familyZeroValue U L (inducedFamily U L a (fun S => X.heightFamilyAt g (Q ∪ S)))

private lemma shift_induced {U : Finset E} {L : Submodule ℝ E}
    (hu : IsRootSet U) (hl : IsLeviSpace U L) (hle : L ≤ a)
    {v v' : Finset E → StrongDual ℝ a → ℂ} (hv : IsFamily U a v) (z : a)
    (hs : ∀ S ∈ parabolics U a, ∀ Λ, v' S Λ = Complex.exp (-(Complex.I * (Λ z : ℂ))) * v S Λ) :
    familyZeroValue U L (inducedFamily U L a v') = familyZeroValue U L (inducedFamily U L a v) := by
  have : (𝓝[weightRegular U L] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hu hl 0)
  obtain ⟨c, hc⟩ := exists_tendsto_cM hu hl (isFamily_inducedFamily hu hle hv)
  let u := fun Λ : StrongDual ℝ L => Complex.exp (-(Complex.I * (extendParam L a Λ z : ℂ)))
  have ht : Tendsto u (𝓝[weightRegular U L] 0) (𝓝 1) := by
    have hu' : Continuous u := Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ z).continuous.comp
        (contDiff_extendParam L a).continuous))).neg)
    have hz : u 0 = 1 := by simp [u, extendParam]
    exact hz ▸ (hu'.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht' := ht.mul hc
  rw [one_mul] at ht'
  rw [familyZeroValue, familyZeroValue, hc.limUnder_eq]
  refine Tendsto.limUnder_eq (ht'.congr' (Eventually.of_forall fun Λ => ?_))
  rw [cM, cM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold Langlands.GMFamily.inducedFamily
  split_ifs with h
  · rw [hs _ h.choose_spec.1, mul_assoc]
  · simp

private lemma initial_family (g : rationalPoints G) : IsFamily R a (X.heightFamilyAt g) := by
  apply isFamily_heightFamily
  intro S hS T hT z hz
  obtain ⟨t, ht, he⟩ := X.A.positive g ⟨S, hS⟩ ⟨T, hT⟩ z hz
  refine ⟨t, ht, ?_⟩
  simp only [Pi.neg_apply, chamberHeight, dite_eq_left hS, dite_eq_left hT, neg_sub_neg]
  exact he

private lemma common_shift (m : rationalPoints M) (g : rationalPoints G) :
    ∃ z : a, ∀ P ∈ parabolics R a, ∀ Λ : StrongDual ℝ a,
      X.heightFamilyAt (rationalPoints.map D.j m * g) P Λ =
        Complex.exp (-(Complex.I * (Λ z : ℂ))) * X.heightFamilyAt g P Λ := by
  let z : a := Submodule.inclusion (show relativeSpace R a ≤ a from inf_le_left)
    (X.A.project (logHeight m))
  have hs (P) (hp : P ∈ parabolics R a) :
      X.chamberHeight (rationalPoints.map D.j m * g) P = z + X.chamberHeight g P := by
    obtain ⟨x, n, k, rfl⟩ := X.A.factor ⟨P, hp⟩ g
    simp only [chamberHeight, dite_eq_left hp]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, X.A.height_eq, X.A.height_eq, logHeight_mul,
      map_add]
    rfl
  refine ⟨z, fun P hp Λ => ?_⟩
  rw [heightFamilyAt, heightFamilyAt, heightFamily, heightFamily, hs P hp, map_add,
    Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]

/-- Translation by a Levi element does not affect the original face weight. -/
lemma arthurFaceWeight_mul (p : rationalPoints M) (H : a) {Q : Finset E} (hQ : Q ∈ faces R a)
    (m : rationalPoints M) (g : rationalPoints G) :
    X.arthurFaceWeight p H Q (rationalPoints.map D.j m * g) = X.arthurFaceWeight p H Q g := by
  obtain ⟨z, hs⟩ := X.common_shift m g
  have hv := X.initial_family g
  have hu := isRootSet_leviRoots X.A.roots hQ
  have ha := isLeviSpace_leviRoots_of_mem_faces X.A.roots X.A.flat hQ
  unfold arthurFaceWeight
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨hle, hl⟩ := (mem_leviSpaces_iff hu ha L).mp hL
  refine congrArg (leviCorrection (leviRoots R Q) a L ((X.correction p).arthurFamily H) * ·) ?_
  exact shift_induced hu hl hle (isFamily_union X.A.roots hQ hv) z
    (fun _ hS => hs _ (union_mem_parabolics X.A.roots hQ hS))

/-- Density on the fixed left quotient, with the same character convention
as `RealJData.density`. -/
def arthurFaceDensity (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (f : rationalPoints G → ℂ) (H : a) (Q : faces R a)
    (q : LeftQuotient (D.stabilizer (X.C p))) : ℂ :=
  weightedOrbit (rationalTwist θ) (D.point (X.exp H * p)) (X.perturbation_le p H) w f q *
    descend _ (X.arthurFaceWeight p H Q.val) (by
      intro h g
      obtain ⟨x, _, hx⟩ := h.property
      rw [← hx, X.arthurFaceWeight_mul p H Q.property]) q

/-- Arthur's original term for a face before parabolic descent. -/
def arthurFaceIntegral [IsAffineHom G.X.hom] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] (w : rationalPoints G →* ℂˣ) (p : rationalPoints M)
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p)) [dg.IsHaarMeasure]
    [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
    (Q : faces R a) (H : a) : ℂ :=
  (realDiscriminantRoot θ (D.point (X.exp H * p)) : ℂ) *
    ∫ q, X.arthurFaceDensity w p f.val H Q q ∂((X.measures p).orbit dg dh).ν

#check arthurFaceIntegral

end RealJData
end Langlands.Stabilization.Local.WeightedReal
