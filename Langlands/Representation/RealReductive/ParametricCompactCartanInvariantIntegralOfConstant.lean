import Langlands.Analysis.BoundedLinearImageSmoothFamily
import Langlands.Representation.RealReductive.CompactCartanOrbitalConvergence
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralOfConstantStatement
import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives
import Langlands.Representation.RealReductive.SchwartzFamilyFiniteNorm

/-! # Parametric compact Cartan regularity from constant regularity -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open Filter Set MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup
open scoped ContDiff ENNReal NNReal _root_.Topology

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

private theorem regularSeminorm_bound (hconstant : CompactCartanInvariantIntegralStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (word : List (R.cartanZeroLieAlgebra h)) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (C : ℝ≥0) (n : ℕ) (left right : Fin n → List R.zeroGroupLieAlgebra) (s : Fin n → ℝ),
      ∀ (f : R.zeroGroup → ℂ), R.schwartzSpace d f →
        ∀ (F : R.rhoCover h P → ℂ),
          Set.EqOn F (R.invariantIntegral h P ν f) (R.rhoCoverRegularSet h P) →
          R.rhoCoverSchwartzSeminorm h P (R.rhoCoverRegularSet h P) word r F ≤
            (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left i) (right i) (s i) f := by
  obtain ⟨smooth, bound, _⟩ := hconstant A G R hR h hh P hP d μ μH ν hν
  obtain ⟨C, n, left, right, s, hbound⟩ := bound word r hr
  refine ⟨C, n, left, right, s, ?_⟩
  intro f hf F hF
  obtain ⟨E, hEsmooth, hE⟩ := smooth f hf
  have hFE : Set.EqOn F E (R.rhoCoverRegularSet h P) := fun x hx =>
    (hF hx).trans (hE x hx).symm
  rw [rhoCoverSchwartzSeminorm_congr hR hh.1 hP isOpen_rhoCoverRegularSet word r hFE]
  exact hbound f hf E hEsmooth hE

private theorem regular_subset_noncompactRegular :
    R.rhoCoverRegularSet h P ⊆ R.rhoCoverNoncompactRegularSet h P :=
  fun _ hx α hα _ => hx α hα

section CartanChart

variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
  (hP : R.IsCartanPositiveSystem h P)

include hR hh hP

private theorem wallExtension_congr {F E : R.rhoCover h P → ℂ}
    (hF : R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) F)
    (heq : Set.EqOn E F (R.rhoCoverNoncompactRegularSet h P)) :
    R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) E := by
  intro x hx
  let chart := fun Y : R.cartanZeroLieAlgebra h => x * R.rhoCoverExp hR hh hP Y
  have hzero : chart 0 = x := by simp [chart, rhoCoverExp_zero]
  have hchart : chart 0 ∈ R.rhoCoverNoncompactRegularSet h P := hzero ▸ hx
  have hcont : Continuous chart := continuous_const.mul (R.continuous_rhoCoverExp hR hh hP)
  have hmem : ∀ᶠ Y in 𝓝 0, chart Y ∈ R.rhoCoverNoncompactRegularSet h P :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_rhoCoverNoncompactRegularSet.mem_nhds hchart)
  simp_rw [rhoCoverExtend_rhoCoverCurve hR hh hP]
  exact (contDiffAt_rhoCoverExpChart hR hh hP hF x hchart).congr_of_eventuallyEq
    (hmem.mono fun Y hY => heq hY)

private theorem wallExtension_unique {F E : R.rhoCover h P → ℂ}
    (hF : R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) F)
    (hE : R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) E)
    (heq : Set.EqOn E F (R.rhoCoverRegularSet h P)) :
    Set.EqOn E F (R.rhoCoverNoncompactRegularSet h P) := by
  intro x hx
  let chart := fun Y : R.cartanZeroLieAlgebra h => x * R.rhoCoverExp hR hh hP Y
  let U := chart ⁻¹' R.rhoCoverRegularSet h P
  have hzero : chart 0 = x := by simp [chart, rhoCoverExp_zero]
  have : (𝓝[U] (0 : R.cartanZeroLieAlgebra h)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      ((dense_rhoCoverRegularSet_preimage_expChart hR hh hP x) 0)
  have h₁ := (contDiffAt_rhoCoverExpChart hR hh hP hE x (hzero ▸ hx)).continuousAt.continuousWithinAt
    (s := U)
  have h₂ := (contDiffAt_rhoCoverExpChart hR hh hP hF x (hzero ▸ hx)).continuousAt.continuousWithinAt
    (s := U)
  have hlim := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    (eventually_nhdsWithin_of_forall (fun Y (hY : Y ∈ U) => heq hY))
  simpa only [hzero] using
    (show E (chart 0) = F (chart 0) from hlim)

private theorem wallExtension_add {F E : R.rhoCover h P → ℂ}
    (hF : R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) F)
    (hE : R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) E) :
    R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) (F + E) := by
  intro x hx
  simpa only [rhoCoverExtend_rhoCoverCurve hR hh hP, Pi.add_apply] using
    ((hF x hx).add (hE x hx))

private theorem wallExtension_smul {F : R.rhoCover h P → ℂ}
    (hF : R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) F) (c : ℝ) :
    R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) (c • F) := by
  intro x hx
  simpa only [rhoCoverExtend_rhoCoverCurve hR hh hP, Pi.smul_apply] using
    ((hF x hx).const_smul c)

private theorem exists_linearWallExtension (d : R.IwasawaCoordinates)
    (I : schwartzSubmodule d →ₗ[ℝ] R.rhoCover h P → ℂ)
    (hext : ∀ f, ∃ E, R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) E ∧
      Set.EqOn E (I f) (R.rhoCoverRegularSet h P)) :
    ∃ T : schwartzSubmodule d →ₗ[ℝ] R.rhoCover h P → ℂ,
      (∀ f, R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) (T f)) ∧
      (∀ f, Set.EqOn (T f) (I f) (R.rhoCoverRegularSet h P)) := by
  classical
  let U := R.rhoCoverNoncompactRegularSet h P
  let E (f : schwartzSubmodule d) : R.rhoCover h P → ℂ := (hext f).choose
  let F (f : schwartzSubmodule d) := U.indicator (E f)
  have hF (f) : R.IsRhoCoverSmoothOn h P U (F f) :=
    wallExtension_congr hR hh hP (hext f).choose_spec.1 fun _ hx => indicator_of_mem hx (E f)
  have heq (f) : Set.EqOn (F f) (I f) (R.rhoCoverRegularSet h P) := fun x hx =>
    (indicator_of_mem (regular_subset_noncompactRegular hx) (E f)).trans ((hext f).choose_spec.2 hx)
  refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ }, hF, heq⟩
  · intro f g
    have h := wallExtension_unique hR hh hP (wallExtension_add hR hh hP (hF f) (hF g))
      (hF (f + g)) (fun x hx => by
        rw [heq (f + g) hx, map_add, Pi.add_apply, Pi.add_apply, heq f hx, heq g hx])
    funext x
    by_cases hx : x ∈ U
    · exact h hx
    · simp [F, indicator_of_notMem hx]
  · intro c f
    have h := wallExtension_unique hR hh hP (wallExtension_smul hR hh hP (hF f) c)
      (hF (c • f)) (fun x hx => by
        rw [heq (c • f) hx, map_smul, Pi.smul_apply, Pi.smul_apply, heq f hx])
    funext x
    by_cases hx : x ∈ U
    · exact h hx
    · simp [F, indicator_of_notMem hx]

end CartanChart

private theorem schwartzDerivativeSeminorm_le_finiteNorm (d : R.IwasawaCoordinates)
    {S : Finset R.SchwartzSeminormIndex} (hS : R.schwartzZeroIndex ∈ S)
    (left right : List R.zeroGroupLieAlgebra) (r : ℝ)
    (hi : (left, right, ⟨max 0 r, le_max_left 0 r⟩) ∈ S) (f : FiniteNormSchwartz d S hS) :
    schwartzDerivativeSeminorm d left right r (f.toSchwartz d hS).val ≤ ENNReal.ofReal ‖f‖ := by
  have hmono : schwartzDerivativeSeminorm d left right r (f.toSchwartz d hS).val ≤
      schwartzDerivativeSeminorm d left right (max 0 r) (f.toSchwartz d hS).val :=
    HarishChandraSchwartz.nu_mono (fun g : R.zeroGroup => R.cartanLength_nonneg (g : G))
      (le_max_right 0 r) _
  apply hmono.trans
  have hfinite := (mem_schwartzSubmodule_iff.mp (f.toSchwartz d hS).2).2
    left right (max 0 r) (le_max_left 0 r)
  have hle := schwartzSeminorm_le_sum d hi (f.toSchwartz d hS)
  rw [← finiteNormSchwartz_norm_eq d hS f] at hle
  exact (ENNReal.ofReal_toReal hfinite.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hle)

private theorem finiteNorm_bounds (hconstant : CompactCartanInvariantIntegralStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (T : schwartzSubmodule d →ₗ[ℝ] R.rhoCover h P → ℂ)
    (hT : ∀ f, R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) (T f))
    (heq : ∀ f, Set.EqOn (T f) (R.invariantIntegral h P ν f.val) (R.rhoCoverRegularSet h P))
    (n : ℕ) :
    ∃ (S : Finset R.SchwartzSeminormIndex) (hS : R.schwartzZeroIndex ∈ S),
      ∀ k ≤ n, ∃ K : ℝ, ∀ (x : R.rhoCover h P) (Y : R.cartanZeroLieAlgebra h),
        x * R.rhoCoverExp hR hh.1 hP Y ∈ R.rhoCoverNoncompactRegularSet h P →
        ∀ f : FiniteNormSchwartz d S hS,
          ‖iteratedFDeriv ℝ k (fun Z => T (f.toSchwartz d hS)
            (x * R.rhoCoverExp hR hh.1 hP Z)) Y‖ ≤ K * ‖f‖ := by
  classical
  let E := R.cartanZeroLieAlgebra h
  let b := Module.finBasis ℝ E
  let J := Σ k : Fin (n + 1), Fin k.val → Fin (Module.finrank ℝ E)
  let word (j : J) : List E := List.ofFn fun i => b (j.2 i)
  choose C m left right r hbound using fun j : J =>
    regularSeminorm_bound hconstant hR hh hP d μ μH ν hν (word j) 0 le_rfl
  let idx (j : J) (i : Fin (m j)) : R.SchwartzSeminormIndex :=
    (left j i, right j i, ⟨max 0 (r j i), le_max_left _ _⟩)
  let S := insert R.schwartzZeroIndex
    ((Finset.univ : Finset (Σ j : J, Fin (m j))).image fun ji => idx ji.1 ji.2)
  have hS : R.schwartzZeroIndex ∈ S := Finset.mem_insert_self _ _
  have hidx (j : J) (i : Fin (m j)) : idx j i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun ji : Σ j : J, Fin (m j) => idx ji.1 ji.2)
      (Finset.mem_univ ⟨j, i⟩))
  have hword (f : FiniteNormSchwartz d S hS) (j : J) (y : R.rhoCover h P)
      (hy : y ∈ R.rhoCoverRegularSet h P) :
      ‖R.rhoCoverIteratedDerivative h P (word j) (T (f.toSchwartz d hS)) y‖ ≤
        ((C j : ℝ) * m j) * ‖f‖ := by
    have hpoint : ENNReal.ofReal
        ‖R.rhoCoverIteratedDerivative h P (word j) (T (f.toSchwartz d hS)) y‖ ≤
        R.rhoCoverSchwartzSeminorm h P (R.rhoCoverRegularSet h P) (word j) 0
          (T (f.toSchwartz d hS)) := by
      simp only [rhoCoverSchwartzSeminorm, Real.rpow_zero, one_mul]
      exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
    have hsource : (∑ i, schwartzDerivativeSeminorm d (left j i) (right j i) (r j i)
        (f.toSchwartz d hS).val) ≤ ∑ _ : Fin (m j), ENNReal.ofReal ‖f‖ :=
      Finset.sum_le_sum fun i _ =>
        schwartzDerivativeSeminorm_le_finiteNorm d hS _ _ _ (hidx j i) f
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    calc
      _ ≤ _ := hpoint.trans (hbound j _ (mem_schwartzSubmodule_iff.mp (f.toSchwartz d hS).2)
        _ (heq (f.toSchwartz d hS)))
      _ ≤ (C j : ℝ≥0∞) * ∑ _ : Fin (m j), ENNReal.ofReal ‖f‖ := by gcongr
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (C j).coe_nonneg, ENNReal.ofReal_mul (Nat.cast_nonneg (m j)),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, mul_assoc]
  let B : ℝ := ∑ j : J, (C j : ℝ) * m j
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hCB (j : J) : (C j : ℝ) * m j ≤ B :=
    Finset.single_le_sum (f := fun i : J => (C i : ℝ) * m i)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  refine ⟨S, hS, fun k hk => ?_⟩
  obtain ⟨K, _, hnorm⟩ :=
    Langlands.Analysis.multilinear_norm_le_of_basis_apply_le (ι := Fin k) (F := ℂ) b
  refine ⟨K * B, fun x Y hY f => ?_⟩
  let chart := fun Z : E => x * R.rhoCoverExp hR hh.1 hP Z
  let U := chart ⁻¹' R.rhoCoverRegularSet h P
  let F := T (f.toSchwartz d hS)
  have : (𝓝[U] Y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    ((dense_rhoCoverRegularSet_preimage_expChart hR hh.1 hP x) Y)
  have hdiff : ContDiffAt ℝ ∞ (F ∘ chart) Y :=
    contDiffAt_rhoCoverExpChart hR hh.1 hP (hT _) x hY
  have hcont : ContinuousAt (fun Z => ‖iteratedFDeriv ℝ k (F ∘ chart) Z‖) Y :=
    ContinuousAt.norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ)
      (hdiff.continuousAt_iteratedFDeriv (k := k) (by simp))
  apply le_of_tendsto (hcont.continuousWithinAt (s := U))
  apply eventually_nhdsWithin_of_forall
  intro Z hZ
  rw [mul_assoc]
  apply hnorm _ _ (mul_nonneg hB (norm_nonneg _))
  intro j
  let jj : J := ⟨⟨k, Nat.lt_succ_of_le hk⟩, j⟩
  change ‖iteratedFDeriv ℝ k (fun W => F (x * R.rhoCoverExp hR hh.1 hP W)) Z
    (fun i => b (j i))‖ ≤ _
  rw [iteratedFDeriv_rhoCoverExpChart_apply hR hh.1 hP isOpen_rhoCoverNoncompactRegularSet
    (hT (f.toSchwartz d hS)) x (regular_subset_noncompactRegular (show chart Z ∈ _ from hZ))]
  exact (hword f jj (chart Z) hZ).trans (mul_le_mul_of_nonneg_right (hCB jj) (norm_nonneg _))

private theorem exists_parametricWallExtension (hconstant : CompactCartanInvariantIntegralStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (I : schwartzSubmodule d →ₗ[ℝ] R.rhoCover h P → ℂ)
    (hI : ∀ f, Set.EqOn (I f) (R.invariantIntegral h P ν f.val) (R.rhoCoverRegularSet h P))
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {family : V → R.zeroGroup → ℂ} (hu : R.IsJointlySmoothZeroGroupFamily family)
    (hs : ∀ (k : ℕ) (w : Fin k → V) (a : V),
      R.schwartzSpace d (fun g => iteratedFDeriv ℝ k (fun b => family b g) a w))
    (hloc : ∀ (k : ℕ) (w : Fin k → V) (left right : List R.zeroGroupLieAlgebra) (r : ℝ) (a : V),
      ∃ C : ℝ≥0, ∀ᶠ b in 𝓝 a, schwartzDerivativeSeminorm d left right r
        (fun g => iteratedFDeriv ℝ k (fun c => family c g) b w) ≤ C) :
    ∃ E : R.rhoCover h P → V → ℂ,
      (∀ x ∈ R.rhoCoverNoncompactRegularSet h P, ∀ a : V,
        ContDiffAt ℝ ∞ (fun p : R.cartanZeroLieAlgebra h × V =>
          R.rhoCoverExtend h P (fun y => E y p.2)
            (R.rhoCoverCurve h P (x : R.cartanSubgroup h × ℂˣ) p.1)) (0, a)) ∧
      (∀ x ∈ R.rhoCoverRegularSet h P, ∀ (k : ℕ) (w : Fin k → V) (a : V),
        iteratedFDeriv ℝ k (E x) a w =
          R.invariantIntegral h P ν (fun g => iteratedFDeriv ℝ k (fun b => family b g) a w) x) := by
  have hext := (hconstant A G R hR h hh P hP d μ μH ν hν).2.2
  obtain ⟨T, hT, heq⟩ := exists_linearWallExtension hR hh.1 hP d I fun f => by
    obtain ⟨E, hE, hreg⟩ := hext f.val (mem_schwartzSubmodule_iff.mp f.2)
    exact ⟨E, hE, fun x hx => (hreg x hx).trans (hI f hx).symm⟩
  have hreg (f : schwartzSubmodule d) :
      Set.EqOn (T f) (R.invariantIntegral h P ν f.val) (R.rhoCoverRegularSet h P) :=
    (heq f).trans (hI f)
  let slice (k : ℕ) (w : Fin k → V) (a : V) : schwartzSubmodule d := ⟨_, hs k w a⟩
  let E (x : R.rhoCover h P) (a : V) := T (slice 0 Fin.elim0 a) x
  let H := R.cartanZeroLieAlgebra h
  let chart (x : R.rhoCover h P) (Y : H) := x * R.rhoCoverExp hR hh.1 hP Y
  let U (x : R.rhoCover h P) := chart x ⁻¹' R.rhoCoverNoncompactRegularSet h P
  have hU (x : R.rhoCover h P) : IsOpen (U x) :=
    isOpen_rhoCoverNoncompactRegularSet.preimage
      (continuous_const.mul (R.continuous_rhoCoverExp hR hh.1 hP))
  have hzero (x : R.rhoCover h P) : chart x 0 = x := by simp [chart, rhoCoverExp_zero]
  have hchart (n : ℕ) (x : R.rhoCover h P) :
      ContDiffOn ℝ n (fun p : H × V => E (chart x p.1) p.2) (U x ×ˢ Set.univ) ∧
        ∀ Y ∈ U x, ∀ k ≤ n, ∀ (a : V) (w : Fin k → V),
          iteratedFDeriv ℝ k (E (chart x Y)) a w = T (slice k w a) (chart x Y) := by
    obtain ⟨S, hS, hbound⟩ := finiteNorm_bounds hconstant hR hh hP d μ μH ν hν T hT hreg n
    let L : FiniteNormSchwartz d S hS →ₗ[ℝ] H → ℂ :=
      { toFun := fun f Y => T (f.toSchwartz d hS) (chart x Y)
        map_add' := fun f g => funext fun Y => congrFun (T.map_add (f.toSchwartz d hS) _) _
        map_smul' := fun c f => funext fun Y => congrFun (T.map_smul c (f.toSchwartz d hS)) _ }
    have hL (f : FiniteNormSchwartz d S hS) : ContDiffOn ℝ n (L f) (U x) := by
      intro Y hY
      exact ((contDiffAt_rhoCoverExpChart hR hh.1 hP (hT (f.toSchwartz d hS)) x hY).of_le
        (by simp)).contDiffWithinAt
    have hLb (Y : H) (hY : Y ∈ U x) (k : ℕ) (hk : k ≤ n) :
        ∃ K : ℝ, ∀ᶠ Z in 𝓝 Y, ∀ f : FiniteNormSchwartz d S hS,
          ‖iteratedFDeriv ℝ k (L f) Z‖ ≤ K * ‖f‖ := by
      obtain ⟨K, hK⟩ := hbound k hk
      exact ⟨K, mem_of_superset ((hU x).mem_nhds hY) fun Z hZ f => hK x Z hZ f⟩
    obtain ⟨hjoint, hdiff⟩ := Langlands.Analysis.boundedLinearImageSmoothFamily H V
      (FiniteNormSchwartz d S hS) ℂ n (U x) (hU x) L hL hLb
      (schwartzParameterSlice d hS hs 0 Fin.elim0)
      ((contDiff_schwartzParameterSlice d hS hs hloc hu 0 Fin.elim0).of_le (by simp))
    refine ⟨hjoint, fun Y hY k hk a w => ?_⟩
    have hD := hdiff Y hY k hk a w
    rw [iteratedFDeriv_schwartzParameterSlice_zero d hS hs hloc hu] at hD
    exact hD
  refine ⟨E, ?_, ?_⟩
  · intro x hx a
    simp_rw [rhoCoverExtend_rhoCoverCurve hR hh.1 hP]
    apply contDiffAt_infty.mpr
    intro n
    exact (hchart n x).1.contDiffAt
      (((hU x).prod isOpen_univ).mem_nhds ⟨show chart x 0 ∈ _ from hzero x ▸ hx, mem_univ a⟩)
  · intro x hx k w a
    have hD := (hchart k x).2 0 (show chart x 0 ∈ _ from hzero x ▸ regular_subset_noncompactRegular hx)
      k le_rfl a w
    rw [hzero] at hD
    exact hD.trans (hreg (slice k w a) hx)

private theorem exists_linearInvariantIntegral (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) (d : R.IwasawaCoordinates)
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hconv : ∀ (f : schwartzSubmodule d) (x : R.rhoCover h P), x ∈ R.rhoCoverRegularSet h P →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup h)
        ((x.val.1 : R.cartanSubgroup h) : R.zeroGroup) f.val) ν) :
    ∃ I : schwartzSubmodule d →ₗ[ℝ] R.rhoCover h P → ℂ,
      ∀ f, Set.EqOn (I f) (R.invariantIntegral h P ν f.val) (R.rhoCoverRegularSet h P) := by
  classical
  let S := R.rhoCoverRegularSet h P
  let H := R.cartanSubgroup h
  let value (f : schwartzSubmodule d) := S.indicator (R.invariantIntegral h P ν f.val)
  let orbit (x : R.rhoCover h P) (f : schwartzSubmodule d) :=
    centralizingOrbitFunction H (x.val.1 : R.zeroGroup) f.val
  have hcentral (x : R.rhoCover h P) : H ≤ Subgroup.centralizer {(x.val.1 : R.zeroGroup)} :=
    fun _ hz => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR hh hz x.val.1.2).eq
  have hadd (x : R.rhoCover h P) (f g : schwartzSubmodule d) :
      orbit x (f + g) = fun q => orbit x f q + orbit x g q := by
    funext q
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    simp only [orbit, centralizingOrbitFunction_mk (hcentral x)]
    rfl
  have hsmul (x : R.rhoCover h P) (c : ℝ) (f : schwartzSubmodule d) :
      orbit x (c • f) = fun q => c • orbit x f q := by
    funext q
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    simp only [orbit, centralizingOrbitFunction_mk (hcentral x)]
    rfl
  refine ⟨{ toFun := value, map_add' := ?_, map_smul' := ?_ }, fun f _ hx => indicator_of_mem hx _⟩
  · intro f g
    funext x
    by_cases hx : x ∈ S
    · simp only [value, Pi.add_apply, indicator_of_mem hx, invariantIntegral, cartanOrbitalIntegral]
      change _ * (∫ q, orbit x (f + g) q ∂ν) =
        _ * (∫ q, orbit x f q ∂ν) + _ * (∫ q, orbit x g q ∂ν)
      rw [hadd, integral_add (hconv f x hx) (hconv g x hx), mul_add]
    · simp [value, indicator_of_notMem hx]
  · intro c f
    funext x
    by_cases hx : x ∈ S
    · simp only [value, Pi.smul_apply, indicator_of_mem hx, invariantIntegral, cartanOrbitalIntegral]
      change _ * (∫ q, orbit x (c • f) q ∂ν) = c • (_ * (∫ q, orbit x f q ∂ν))
      rw [hsmul, integral_smul, mul_smul_comm]
    · simp [value, indicator_of_notMem hx]

/-- The constant compact Cartan theorem implies its full smooth-family form. -/
theorem parametricCompactCartanInvariantIntegralOfConstant :
    ParametricCompactCartanInvariantIntegralOfConstantStatement.{u, v} := by
  intro hconstant A _ _ _ _ _ G _ _ _ R hR h hh P hP d μ _ μH _ _ ν hν
  obtain ⟨I, hI⟩ := exists_linearInvariantIntegral hR hh.1.1 d ν
    (integrable_schwartzOrbit_compactCartan hconstant hR hh hP d μ μH ν hν)
  have hwall {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (family : V → R.zeroGroup → ℂ) :=
    exists_parametricWallExtension hconstant hR hh hP d μ μH ν hν I hI (family := family)
  refine ⟨?_, ?_, fun _ _ _ _ family => hwall family⟩
  · intro V _ _ _ family hu hs hloc
    obtain ⟨E, hE, hderiv⟩ := hwall family hu hs hloc
    exact ⟨E, fun x hx => hE x (regular_subset_noncompactRegular hx), hderiv⟩
  · intro word r hr
    obtain ⟨C, n, left, right, s, hbound⟩ := regularSeminorm_bound
      hconstant hR hh hP d μ μH ν hν word r hr
    refine ⟨C, n, left, right, s, ?_⟩
    intro V _ _ _ family _ hs _ E _ hderiv k w a
    exact hbound _ (hs k w a) _ (fun x hx => hderiv x hx k w a)

end Langlands.RealReductive
