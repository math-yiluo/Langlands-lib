import Langlands.Endoscopy.Weighted.LocalOrbit
import Langlands.Endoscopy.Weighted.LocalVerticesProof
import Langlands.Endoscopy.Weighted.LieClassChangeProof
import Langlands.Analysis.Local.QuotientConjugateProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Independence of the local class sum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj NNReal ENNReal GeometricLie RationalLie
open scoped GroupScheme.Lie.FieldLie

universe u v

set_option backward.isDefEq.respectTransparency false

section Abstract

/-- Conjugation by `r` as a topological group isomorphism from the stabilizer
of `x` onto the stabilizer of `y = r • x`. -/
def stabilizerConj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type*} [MulAction G X] {x y : X} {r : G} (h : y = r • x) :
    stabilizer G x ≃ₜ* stabilizer G y where
  toMulEquiv := stabilizerEquivStabilizer h
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    have hf : (Subtype.val ∘ fun a => stabilizerEquivStabilizer h a) =
        fun a : stabilizer G x => r * a.val * r⁻¹ := by
      funext a
      simp only [Function.comp_apply, stabilizerEquivStabilizer_apply, MulAut.conj_apply]
    exact hf ▸ (continuous_const.mul continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    have hf : (Subtype.val ∘ fun a => (stabilizerEquivStabilizer h).symm a) =
        fun a : stabilizer G y => r⁻¹ * a.val * r⁻¹⁻¹ := by
      funext a
      simp only [Function.comp_apply, stabilizerEquivStabilizer_symm_apply, MulAut.conj_apply]
    exact hf ▸ (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem stabilizerConj_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type*} [MulAction G X] {x y : X} {r : G} (h : y = r • x) (a : stabilizer G x) :
    (stabilizerConj h a).val = r * a.val * r⁻¹ := by
  change (stabilizerEquivStabilizer h a).val = _
  simp only [stabilizerEquivStabilizer_apply, MulAut.conj_apply]

/-- A topological group isomorphism carries a Haar measure giving mass one to a
largest compact subgroup to the Haar measure with the same normalization. -/
theorem measurePreserving_of_largestCompact {S T : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [MeasurableSpace S] [BorelSpace S] [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T] (e : S ≃ₜ* T)
    (mu : Measure S) [mu.IsHaarMeasure] (ν : Measure T) [ν.IsHaarMeasure]
    (hμ : ∃ H : Subgroup S, IsCompact (H : Set S) ∧
      (∀ J : Subgroup S, IsCompact (J : Set S) → J ≤ H) ∧ mu (H : Set S) = 1)
    (hν : ∃ K : Subgroup T, IsCompact (K : Set T) ∧
      (∀ J : Subgroup T, IsCompact (J : Set T) → J ≤ K) ∧ ν (K : Set T) = 1) :
    MeasurePreserving e mu ν := by
  obtain ⟨H, hH, hHmax, hμH⟩ := hμ
  obtain ⟨K, hK, hKmax, hνK⟩ := hν
  have hmeas : Measurable e := e.continuous.measurable
  have hpre : e ⁻¹' (K : Set T) = (H : Set S) := by
    have h₁ : K.comap e.toMulEquiv.toMonoidHom ≤ H := hHmax _ (by
      rw [Subgroup.coe_comap]
      exact e.toHomeomorph.isCompact_preimage.2 hK)
    have h₂ : H.map e.toMulEquiv.toMonoidHom ≤ K := hKmax _ (by
      rw [Subgroup.coe_map]
      exact hH.image e.continuous)
    ext s
    constructor
    · intro hs
      exact h₁ hs
    · intro hs
      exact h₂ ⟨s, hs, rfl⟩
  have heq := Measure.isMulLeftInvariant_eq_smul (mu.map e) ν
  have hc : Measure.haarScalarFactor (mu.map e) ν = 1 := by
    have h := congrArg (fun m : Measure T => m (K : Set T)) heq
    simp only [Measure.map_apply hmeas hK.isClosed.measurableSet, hpre, hμH,
      Measure.smul_apply, hνK, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact (ENNReal.coe_eq_one.mp h.symm)
  refine ⟨hmeas, ?_⟩
  rw [heq, hc, one_smul]

/-- A change of representative `y = r • x`, which is also the image of `x` under a
Lie algebra automorphism, preserves the normalized weighted integral when both
stabilizer measures give mass one to a largest compact subgroup, both quotient
measures are compatible with the same ambient measure, and the hull volumes
correspond under `[g] ↦ [r g]`. -/
theorem weightedLieIntegral_eq_of_largestCompact {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {L : Type*} [LieRing L]
    [LieAlgebra F L] {G : Type u} [Group G] [MulAction G L] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hsc : SecondCountableTopology G) (ht2 : T2Space G)
    (x y : L) (r : G) (hr : r • x = y) (e : L ≃ₗ⁅F⁆ L) (he : e x = y)
    (hy : IsClosed (stabilizer G y : Set G))
    [mx : MeasurableSpace (LeftQuotient (stabilizer G x))]
    [bx : BorelSpace (LeftQuotient (stabilizer G x))]
    [my : MeasurableSpace (LeftQuotient (stabilizer G y))]
    [byq : BorelSpace (LeftQuotient (stabilizer G y))]
    (dg : Measure G) [hdg : dg.IsMulLeftInvariant]
    (dt : Measure (stabilizer G x)) [hdtH : dt.IsHaarMeasure] [hdtR : dt.IsMulRightInvariant]
    (dt' : Measure (stabilizer G y)) [hdtH' : dt'.IsHaarMeasure] [hdtR' : dt'.IsMulRightInvariant]
    (hdt : ∃ H : Subgroup (stabilizer G x), IsCompact (H : Set (stabilizer G x)) ∧
      (∀ J : Subgroup (stabilizer G x), IsCompact (J : Set (stabilizer G x)) → J ≤ H) ∧
        dt (H : Set (stabilizer G x)) = 1)
    (hdt' : ∃ H : Subgroup (stabilizer G y), IsCompact (H : Set (stabilizer G y)) ∧
      (∀ J : Subgroup (stabilizer G y), IsCompact (J : Set (stabilizer G y)) → J ≤ H) ∧
        dt' (H : Set (stabilizer G y)) = 1)
    (ν : Measure (LeftQuotient (stabilizer G x))) (ν' : Measure (LeftQuotient (stabilizer G y)))
    (hν : IsCompatible (stabilizer G x) dg dt ν) (hν' : IsCompatible (stabilizer G y) dg dt' ν')
    {I I' : Type*} [Finite I] [Finite I'] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (mu : Measure V)
    [mu.IsAddHaarMeasure] (Y : LeftQuotient (stabilizer G x) → I → V)
    (Y' : LeftQuotient (stabilizer G y) → I' → V)
    (hY : ∀ g : G, arthurWeight mu (Y' (Quotient.mk _ (r * g))) =
      arthurWeight mu (Y (Quotient.mk _ g)))
    (f : L → ℂ) :
    weightedLieIntegral F G x ν mu Y f = weightedLieIntegral F G y ν' mu Y' f := by
  have := hsc
  have := ht2
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : LocallyCompactSpace (stabilizer G y) := hy.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let φ := stabilizerConj hr.symm
  have hpres : MeasurePreserving φ dt dt' :=
    measurePreserving_of_largestCompact φ dt dt' hdt hdt'
  obtain ⟨q, hq, -, hall⟩ := conjugateMeasure G (stabilizer G x) (stabilizer G y) hy r φ
    (stabilizerConj_apply hr.symm) dg dt dt' hpres ν hν
  have hqm : MeasurePreserving q.toMeasurableEquiv ν ν' := hall ν' hν'
  have hdisc : lieDiscriminantFactor F y = lieDiscriminantFactor F x := by
    unfold lieDiscriminantFactor
    rw [← he, lieDiscriminant_lieEquiv]
  unfold weightedLieIntegral
  rw [hdisc]
  refine congrArg ((lieDiscriminantFactor F x : ℂ) * ·) ?_
  unfold arthurIntegral
  rw [← hqm.integral_comp' (arthurIntegrand mu Y' (orbitFunction G y f))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  induction z using Quotient.inductionOn with
  | h g =>
    have hz : q.toMeasurableEquiv (Quotient.mk _ g) = Quotient.mk _ (r * g) := hq g
    simp only [arthurIntegrand, hz, hY g]
    rw [← orbitFunction_change hr f q hq (Quotient.mk _ g), hq g]

end Abstract

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    [IsAffineHom M.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} {x : RationalLie.Space M}
    (D E : LocalParabolics B i) {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (pr : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]
    (O O' : LocalOrbit i x)

attribute [local instance] pointTop

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
local instance : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
local instance : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

local instance : MeasurableSpace (rationalPoints G) := borel _

local instance : BorelSpace (rationalPoints G) := ⟨rfl⟩

omit [IsAffine M.X.left] in
/-- The hull volume at `[i(n) g]` for the second representative and chart equals the
hull volume at `[g]` for the first. -/
theorem LocalOrbit.weight_change (n : rationalPoints M) (c : LeviClasses x)
    (g : rationalPoints G) :
    arthurWeight dv ((O'.data E pr dv).Y c (Quotient.mk _ (rationalPoints.map i n * g))) =
      arthurWeight dv ((O.data D pr dv).Y c (Quotient.mk _ g)) := by
  refine (O'.weight E pr dv c _).trans ?_
  refine Eq.trans ?_ (O.weight D pr dv c g).symm
  have hv : E.vertex pr (rationalPoints.map i n * g) =
      fun a => pr (-valuationHeight M n) + E.vertex pr g a :=
    funext (E.vertex_mul pr n g)
  rw [hv, arthurWeight_add_const]
  unfold arthurWeight
  rw [E.range_vertex D pr g]


/-- One class term of the sum for `O` and the chart `D` equals the corresponding
term for `O'` and the chart `E`. Both sides are compared on the rational points of
`G` acting on the rational Lie algebra. -/
theorem LocalOrbit.term_eq (m : (O.data D pr dv).Measures) (m' : (O'.data E pr dv).Measures)
    (hm : m.Standard) (hm' : m'.Standard) (c : LeviClasses x) :
    weightedLieIntegral F (O.data D pr dv).G ((O.data D pr dv).point c) (m.ν c)
        (O.data D pr dv).μ ((O.data D pr dv).Y c) (unitTest (O.data D pr dv).U) =
      weightedLieIntegral F (O'.data E pr dv).G ((O'.data E pr dv).point c) (m'.ν c)
        (O'.data E pr dv).μ ((O'.data E pr dv).Y c) (unitTest (O'.data E pr dv).U) := by
  obtain ⟨n, hn⟩ := O.point_change O' c
  have hr : @SMul.smul (rationalPoints G) (RationalLie.Space G) _ (rationalPoints.map i n)
      ((O.data D pr dv).point c) = (O'.data E pr dv).point c := hn
  exact weightedLieIntegral_eq_of_largestCompact (F := F) (L := RationalLie.Space G)
    (G := rationalPoints G) (mx := (O.data D pr dv).quot c) (bx := (O.data D pr dv).borelQ c)
    (my := (O'.data E pr dv).quot c) (byq := (O'.data E pr dv).borelQ c)
    (hdtH := m.haar c) (hdtR := m.right c) (hdtH' := m'.haar c) (hdtR' := m'.right c)
    (rationalPoint_secondCountableTopology F G) (rationalPoint_t2Space F G)
    ((O.data D pr dv).point c) ((O'.data E pr dv).point c)
    (rationalPoints.map i n) hr (RationalLie.conjugation G (rationalPoints.map i n)) hr
    (O'.closed c) (RationalLie.groupHaar B) (m.dt c) (m'.dt c) (hm c) (hm' c) (m.ν c) (m'.ν c)
    (m.compatible c) (m'.compatible c) dv ((O.data D pr dv).Y c) ((O'.data E pr dv).Y c)
    (fun g => O.weight_change D E pr dv O' n c g) (unitTest (RationalLie.lattice B))

omit [IsAffine M.X.left] in
/-- The class sum written over the Levi classes of `x`. -/
theorem LocalOrbit.value_eq (m : (O.data D pr dv).Measures) (w : LeviClasses x → ℂ) :
    (O.data D pr dv).value m w = ∑ c ∈ @Finset.univ _ (@Fintype.ofFinite _ O.finite),
      w c * weightedLieIntegral F (O.data D pr dv).G ((O.data D pr dv).point c) (m.ν c)
        (O.data D pr dv).μ ((O.data D pr dv).Y c) (unitTest (O.data D pr dv).U) := rfl

/-- The class sums for `(O, D, m)` and `(O', E, m')` agree. -/
theorem LocalOrbit.value_change (m : (O.data D pr dv).Measures)
    (m' : (O'.data E pr dv).Measures) (hm : m.Standard) (hm' : m'.Standard)
    (w : LeviClasses x → ℂ) : (O.data D pr dv).value m w = (O'.data E pr dv).value m' w :=
  (O.value_eq D pr dv m w).trans ((Finset.sum_congr rfl fun c _ =>
    congrArg (w c * ·) (O.term_eq D E pr dv O' m m' hm hm' c)).trans
      (O'.value_eq E pr dv m' w).symm)

end Local

/-- With the standard compact normalization, the local class sum does not depend
on the Levi representatives, the local parabolic chart or the compatible
quotient measures. -/
theorem localOrbitIndependence : LocalOrbitIndependenceStatement.{u, v} := by
  intro F _ _ _ _ G M _ _ _ _ _ _ _ B i x _ D E V _ _ _ _ _ pr dv _ O O' m m' hm hm' w
  exact O.value_change D E pr dv O' m m' hm hm' w

end Langlands.Endoscopy.Weighted
