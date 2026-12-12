import Langlands.Representation.RealReductive.InvariantIntegralExtensionChart
import Langlands.Representation.RealReductive.CartanCoefficientSum
import Langlands.Representation.RealReductive.EllipticRhoCoverExpansion
import Langlands.Representation.RealReductive.RhoCoverHaar
import Langlands.Representation.RealReductive.RhoCoverSmoothContinuity
import Batteries.Tactic.OpenPrivate

/-! # Derivatives in the lifted Cartan exponential coordinates -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open Filter Set
open scoped ContDiff _root_.Topology

open private cartanZeroExp_nhds from
  Langlands.Representation.RealReductive.RhoCoverSmoothContinuity
open private cartanZeroExpToSubgroup_add from
  Langlands.Representation.RealReductive.CartanSubgroupExponential

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

private theorem isOpen_rootRegularSet (roots : Finset (h →ₗ[ℝ] ℂ)) :
    IsOpen {x : R.rhoCover h P | ∀ α ∈ roots, (R.cartanRootCharacter h α x.val.1 : ℂ) ≠ 1} := by
  classical
  induction roots using Finset.induction_on with
  | empty => simp
  | insert α s _ ih =>
    let ξ (x : R.rhoCover h P) : ℂ := R.cartanRootCharacter h α x.val.1
    have hξ : Continuous ξ := Units.continuous_val.comp
      ((R.continuous_cartanRootCharacter h α).comp (continuous_fst.comp continuous_subtype_val))
    have hne : IsOpen {x | ξ x ≠ 1} := (isClosed_eq hξ continuous_const).isOpen_compl
    simpa only [Finset.forall_mem_insert, Set.ofPred_and, ξ] using hne.inter ih

/-- The regular locus of the ρ-cover is open. -/
theorem isOpen_rhoCoverRegularSet : IsOpen (R.rhoCoverRegularSet h P) :=
  isOpen_rootRegularSet P

/-- Avoiding the noncompact imaginary root walls is an open condition. -/
theorem isOpen_rhoCoverNoncompactRegularSet : IsOpen (R.rhoCoverNoncompactRegularSet h P) := by
  classical
  simpa only [rhoCoverNoncompactRegularSet, Finset.mem_filter, and_imp] using
    (isOpen_rootRegularSet (P := P) (P.filter (R.IsNoncompactImaginaryCartanRoot h)))

/-- The derivative along the lifted exponential depends on the function on any open domain. -/
theorem rhoCoverDerivative_congr (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hP : R.IsCartanPositiveSystem h P) {U : Set (R.rhoCover h P)} (hU : IsOpen U)
    (Y : R.cartanZeroLieAlgebra h) {F H : R.rhoCover h P → ℂ} (hFH : Set.EqOn F H U) :
    Set.EqOn (R.rhoCoverDerivative h P Y F) (R.rhoCoverDerivative h P Y H) U := by
  intro x hx
  let curve (t : ℝ) := x * R.rhoCoverExp hR hh hP (t • Y)
  have hcurve : Continuous curve := continuous_const.mul
    ((R.continuous_rhoCoverExp hR hh hP).comp (continuous_id.smul continuous_const))
  have hzero : curve 0 = x := by simp [curve, rhoCoverExp_zero hR hh hP]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), curve t ∈ U :=
    hcurve.continuousAt.preimage_mem_nhds (hU.mem_nhds (hzero ▸ hx))
  have heq : (fun t => F (curve t)) =ᶠ[𝓝 (0 : ℝ)] fun t => H (curve t) :=
    hnear.mono fun _ ht => hFH ht
  simpa only [rhoCoverDerivative, rhoCoverExtend_rhoCoverCurve hR hh hP, curve] using heq.deriv_eq

/-- The Schwartz seminorm on an open domain depends only on the restriction to that domain. -/
theorem rhoCoverSchwartzSeminorm_congr (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hP : R.IsCartanPositiveSystem h P) {U : Set (R.rhoCover h P)} (hU : IsOpen U)
    (word : List (R.cartanZeroLieAlgebra h)) (r : ℝ)
    {F H : R.rhoCover h P → ℂ} (hFH : Set.EqOn F H U) :
    R.rhoCoverSchwartzSeminorm h P U word r F = R.rhoCoverSchwartzSeminorm h P U word r H := by
  have hword : Set.EqOn (R.rhoCoverIteratedDerivative h P word F)
      (R.rhoCoverIteratedDerivative h P word H) U := by
    induction word with
    | nil => exact hFH
    | cons Y word ih => exact rhoCoverDerivative_congr hR hh hP hU Y ih
  unfold rhoCoverSchwartzSeminorm
  exact iSup_congr fun x => iSup_congr fun hx => by rw [hword hx]

/-- Smoothness at the identity of each translated chart gives smoothness at the corresponding
point in any chart. -/
theorem contDiffAt_rhoCoverExpChart (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hP : R.IsCartanPositiveSystem h P) {U : Set (R.rhoCover h P)}
    {F : R.rhoCover h P → ℂ} (hF : R.IsRhoCoverSmoothOn h P U F)
    (x : R.rhoCover h P) {Y : R.cartanZeroLieAlgebra h}
    (hY : x * R.rhoCoverExp hR hh hP Y ∈ U) :
    ContDiffAt ℝ ∞ (fun Z => F (x * R.rhoCoverExp hR hh hP Z)) Y := by
  let e := R.rhoCoverExp hR hh hP
  have hlocal : ContDiffAt ℝ ∞ (fun Z => F ((x * e Y) * e Z)) 0 := by
    simpa only [rhoCoverExtend_rhoCoverCurve hR hh hP, e] using hF (x * e Y) hY
  have htranslate : ContDiffAt ℝ ∞ (fun Z : R.cartanZeroLieAlgebra h => Z - Y) Y :=
    contDiffAt_id.sub contDiffAt_const
  have hcenter : ContDiffAt ℝ ∞ (fun Z => F ((x * e Y) * e Z)) (Y - Y) := by
    simpa only [sub_self] using hlocal
  have hcomp := ContDiffAt.comp (f := fun Z : R.cartanZeroLieAlgebra h => Z - Y)
    Y hcenter htranslate
  simpa only [Function.comp_def, e, mul_assoc, ← R.rhoCoverExp_add hR hh hP,
    ← add_sub_assoc, add_sub_cancel_left] using hcomp

/-- A word of invariant derivatives is the Fréchet derivative in the exponential chart
evaluated on the corresponding ordered list of directions. -/
theorem iteratedFDeriv_rhoCoverExpChart_apply (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    {U : Set (R.rhoCover h P)} (hU : IsOpen U)
    {F : R.rhoCover h P → ℂ} (hF : R.IsRhoCoverSmoothOn h P U F)
    (x : R.rhoCover h P) {Y : R.cartanZeroLieAlgebra h}
    (hY : x * R.rhoCoverExp hR hh hP Y ∈ U) (n : ℕ) (w : Fin n → R.cartanZeroLieAlgebra h) :
    iteratedFDeriv ℝ n (fun Z => F (x * R.rhoCoverExp hR hh hP Z)) Y w =
      R.rhoCoverIteratedDerivative h P (List.ofFn w) F (x * R.rhoCoverExp hR hh hP Y) := by
  induction n generalizing Y with
  | zero => simp [iteratedFDeriv_zero_apply, rhoCoverIteratedDerivative]
  | succ n ih =>
    let e := R.rhoCoverExp hR hh hP
    let f := fun Z => F (x * e Z)
    let g := fun Z => iteratedFDeriv ℝ n f Z (Fin.tail w)
    let line := fun t : ℝ => Y + t • w 0
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) Y :=
      (contDiffAt_rhoCoverExpChart hR hh hP hF x hY).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top n)
    have hline : HasDerivAt line (w 0) 0 := by
      simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const (w 0)).const_add Y)
    have hderiv : deriv (g ∘ line) 0 = (fderiv ℝ g Y) (w 0) :=
      (((hdiff.continuousMultilinear_apply_const (Fin.tail w)).hasFDerivAt).comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp [line])).deriv
    change iteratedFDeriv ℝ (n + 1) f Y w = _
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    change (fderiv ℝ g Y) (w 0) = _
    rw [← hderiv, List.ofFn_succ, rhoCoverIteratedDerivative, List.foldr_cons]
    apply EventuallyEq.deriv_eq
    have hlineContinuous : Continuous line :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpath : Continuous (fun t => x * e (line t)) :=
      continuous_const.mul ((R.continuous_rhoCoverExp hR hh hP).comp hlineContinuous)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), x * e (line t) ∈ U :=
      hpath.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [line, e] using hY))
    filter_upwards [hnear] with t ht
    simp only [Function.comp_apply, g, f, e,
      rhoCoverExtend_rhoCoverCurve hR hh hP, mul_assoc, ← R.rhoCoverExp_add hR hh hP]
    exact ih ht (Fin.tail w)

/-- The Cartan exponential is open because it covers a neighborhood of the identity
with the image of each ball about zero. -/
theorem isOpenMap_cartanZeroExpToSubgroup (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) : IsOpenMap (R.cartanZeroExpToSubgroup hR hh) := by
  let e := R.cartanZeroExpToSubgroup hR hh
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS Y hY
  obtain ⟨V, hV, hVexp⟩ := cartanZeroExp_nhds hR hh hε
  have htranslate : Continuous (fun z : R.cartanSubgroup h => (e Y)⁻¹ * z) :=
    continuous_const.mul continuous_id
  have hnear : (fun z : R.cartanSubgroup h => (e Y)⁻¹ * z) ⁻¹' V ∈ 𝓝 (e Y) :=
    htranslate.tendsto' (e Y) 1 (inv_mul_cancel _) hV
  refine mem_of_superset hnear fun z hz => ?_
  obtain ⟨Z, hZ, heZ⟩ := hVexp _ hz
  refine ⟨Y + Z, hball ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hZ
  · change e (Y + Z) = z
    rw [show e (Y + Z) = e Y * e Z from cartanZeroExpToSubgroup_add R hR hh Y Z,
      show e Z = (e Y)⁻¹ * z from heZ, mul_inv_cancel_left]

/-- In every lifted Cartan exponential chart the regular points are dense. -/
theorem dense_rhoCoverRegularSet_preimage_expChart (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P) (x : R.rhoCover h P) :
    Dense ((fun Y => x * R.rhoCoverExp hR hh hP Y) ⁻¹' R.rhoCoverRegularSet h P) := by
  let q := R.rhoCoverProjection h P
  let S : Set (R.cartanSubgroup h) :=
    {z | ∀ α ∈ P, (R.cartanRootCharacter h α z : ℂ) ≠ 1}
  have hS : Dense S := by
    have himage := (R.rhoCoverProjection_surjective h P).denseRange.dense_image
      (R.continuous_rhoCoverProjection P) (R.dense_rhoCoverRegularSet hR hh hP)
    exact himage.mono (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  exact hS.preimage ((isOpenMap_mul_left x.val.1).comp (isOpenMap_cartanZeroExpToSubgroup hR hh.1))

end Langlands.RealReductive.RealReductiveGroup
