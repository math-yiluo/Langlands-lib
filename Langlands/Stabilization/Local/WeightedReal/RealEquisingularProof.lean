import Langlands.Stabilization.Local.WeightedReal.RealEquisingular
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Regular orbital agreement on invariant neighborhoods

This file proves `RealEquisingularSeparationStatement`, the local comparison
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.3, p. 475, and V.1.11, pp. 489–490: two classes of compact
tests whose regular orbital integrals agree on an invariant neighborhood of a
semisimple fibre have the same pairing with every geometric distribution
supported on that fibre, and hence with the span over equisingular classes. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {M : GroupScheme (Spec (CommRingCat.of ℝ))} {β : M ≅ M}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V (rationalPoints M)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints M)]
  {D : SourceData β} {h : Transfer.Archimedean.OrbitalStatement.{0}}

/-- If the compact test `g` is the product of `f` with a function `m` invariant
under twisted conjugation, then each regular orbital integral of `g` is the
value of `m` at the index times the orbital integral of `f`. -/
private theorem realSourceForm_multiplier (p : Regular β)
    (f g : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints M))
    (m : rationalPoints M → ℂ) (hm : ∀ x y, m ((rationalTwist β).conj x y) = m y)
    (hg : ∀ x, g.val x = m x * f.val x) :
    realSourceForm V D p h g = m p.val * realSourceForm V D p h f := by
  change (∫ t, sourceRestriction V D p g t ∂(D.orbit p).ν) =
    m p.val * ∫ t, sourceRestriction V D p f t ∂(D.orbit p).ν
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  induction t using Quotient.inductionOn with
  | _ x =>
    change weightedOrbit (rationalTwist β) p.val le_rfl D.ω g.val _ =
      m p.val * weightedOrbit (rationalTwist β) p.val le_rfl D.ω f.val _
    unfold weightedOrbit
    split
    · change (D.ω x : ℂ) * g.val ((rationalTwist β).conj x p.val) =
        m p.val * ((D.ω x : ℂ) * f.val ((rationalTwist β).conj x p.val))
      rw [hg, hm, mul_left_comm]
    · exact (mul_zero _).symm

/-- Agreement of the regular orbital integrals of `f` and `g` on an invariant
neighborhood of the fibre `realClassFibre β s` gives equal pairings of `f` and
`g` with every geometric distribution supported on that fibre. -/
theorem realGermAgreement.eq_on_geomAt {s : rationalPoints M}
    {f g : (realArchOrbital V D h).Q} (ha : realGermAgreement V D h s f g) :
    ∀ δ ∈ realGeomAt V D h s, δ f = δ g := by
  let A := realArchOrbital V D h
  obtain ⟨q, hq, hi, hzero, he⟩ := ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let m : rationalPoints M → ℂ := fun x => b (q x)
  have hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ m :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (b.contDiff.contMDiff.comp hq)
  have hmi (x y) : m ((rationalTwist β).conj x y) = m y := by simp only [m, hi]
  obtain ⟨u, hu⟩ := A.proj_surjective (f - g)
  let v : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints M) := u
  let w : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints M) :=
    ⟨fun x => m x * v.val x, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (hm.prodMk_space v.property.1), HasCompactSupport.mul_left (f := m) v.property.2⟩
  have hw : A.proj w = 0 := by
    suffices hw : (w : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints M)) ∈
        realSourceKernel V D h from (Submodule.Quotient.mk_eq_zero _).mpr hw
    apply (Submodule.mem_iInf (fun p : Regular β => LinearMap.ker (realSourceForm V D p h))).mpr
    intro p
    rw [LinearMap.mem_ker]
    rw [realSourceForm_multiplier p v w m hmi (fun _ => rfl)]
    by_cases hpr : q p.val ∈ Metric.ball 0 r
    · have hp : A.tests.eval p (A.proj u) = 0 := by
        rw [hu, map_sub]
        exact sub_eq_zero.mpr (hball hpr p rfl)
      exact mul_eq_zero_of_right _ hp
    · have hp : m p.val = 0 := by
        change (b (q p.val) : ℂ) = 0
        rw [b.zero_of_le_dist (le_of_not_gt hpr), Complex.ofReal_zero]
      rw [hp, zero_mul]
  intro δ hδ
  rw [← sub_eq_zero, ← map_sub, ← hu]
  let w' : A.tests.Test := w
  have hsub : u - w' ∈ A.away (realClassFibre β s) := by
    apply Set.disjoint_left.mpr
    intro x hx hxs
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    have hn : Metric.ball (0 : ℝ) (r / 2) ∈ 𝓝 (q x) := by
      rw [hzero x hxs]
      exact Metric.ball_mem_nhds _ (half_pos hr)
    filter_upwards [hq.continuous.continuousAt.preimage_mem_nhds hn] with y hy
    change v.val y - (b (q y) : ℂ) * v.val y = 0
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), Complex.ofReal_one,
      one_mul, sub_self]
  have hd := hδ.2 (u - w') hsub
  rw [map_sub, show A.proj w' = 0 from hw, sub_zero] at hd
  exact hd

/-- MW V.1.3 and V.1.11: local agreement of regular orbital integrals separates
the equisingular geometric distributions over the reals. -/
theorem realEquisingularSeparation : RealEquisingularSeparationStatement := by
  intro h G α L _ _ _ V _ _ _ _ _ D
  let A := realArchOrbital V D h
  refine ⟨fun _ _ _ ha => ha.eq_on_geomAt, iSup_le fun _ => inf_le_left, ?_⟩
  intro f g ha
  let e : (A.Q →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun δ => δ (f - g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : realEquisingularGeom L V D h ≤ LinearMap.ker e := by
    refine iSup_le fun s δ hδ => ?_
    change δ (f - g) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((ha s.val s.property).eq_on_geomAt δ hδ)
  intro δ hδ
  have he : δ (f - g) = 0 := hle hδ
  rwa [map_sub, sub_eq_zero] at he

end Langlands.Stabilization.Local.WeightedReal
