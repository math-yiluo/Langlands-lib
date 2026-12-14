import Langlands.Representation.RealReductive.ConnectedLimitSplitWall
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.CompactCartanFullHighestWeightQuotient

/-! # The finite-dimensional tensor phase at a Cayley wall -/
noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

private theorem deriv_wall_exp (a : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (t • a)) a 0 := by
  simpa only [id_eq, zero_smul, Complex.exp_zero, one_smul, one_mul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const a).cexp

private theorem coord_eigenvalue {J E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Module.Basis J ℂ E) (j : J) {y : E} {a : ℂ} (hy : y = a • f j) :
    f.coord j y = a := by
  rw [hy, map_smul]
  simp [Module.Basis.coord_apply]

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j

section

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open scoped Matrix.Norms.Operator in
private theorem exists_intertwiner_commuting (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : L)
    (A : Module.End ℂ V) (hA : A * d x = d x * A) :
    ∃ U : V ≃ₗ[ℂ] V, (∀ y v, d (expAd L x y) (U v) = U (d y v)) ∧ ∀ v, A (U v) = U (A v) := by
  let := AdjointEnd.normedRing V
  let := AdjointEnd.normedAlgebra V
  let B := Module.End ℂ V
  obtain ⟨u, hu⟩ := isUnit_exp_of_moduleTopology B (d x)
  let b := Module.finBasis ℂ B
  have h : LinearMap.mulLeftRight ℂ (u.val, u.inv) = expAd B (d x) := by
    apply (LinearMap.toMatrix b b).injective
    rw [toMatrix_expAd, show LieAlgebra.ad ℂ B (d x) =
      LinearMap.mulLeft ℂ (d x) - LinearMap.mulRight ℂ (d x) by ext y; rfl]
    have hp : ([d x].map NormedSpace.exp).prod = u.val := by
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hu.symm
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      toMatrix_conjugation_eq_prod_exp b u [d x] hp
  have hc := expAd_comp_of_lie d.toLinearMap (fun x y => d.map_lie x y) x
  change (expAd B (d x)).comp d.toLinearMap = _ at hc
  rw [← h] at hc
  have ha : ⁅d x, A⁆ = 0 := sub_eq_zero.mpr hA.symm
  have hfix : expAd B (d x) A = A := expAd_apply_of_lie_eq_zero ha
  rw [← h] at hfix
  refine ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u, ?_, ?_⟩
  · intro y v
    have he : u.val * d y * u.inv = d (expAd L x y) := LinearMap.congr_fun hc y
    change d (expAd L x y) (u.val v) = u.val (d y v)
    rw [← he, ← Module.End.mul_apply, mul_assoc, u.inv_val, mul_one]
    rfl
  · intro v
    change u.val * A * u.inv = A at hfix
    have he := congrArg (· * u.val) hfix
    rw [mul_assoc, u.inv_val, mul_one] at he
    exact LinearMap.congr_fun he.symm v

end

namespace RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {h : LieSubalgebra ℝ R.lieAlgebra}
  {F : HilbertRepresentation.{v,w} G} [FiniteDimensional ℂ F.Space]
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet)}
  {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)}
  (hF : IsHarishChandraModuleOf R F.toFrechet ρ d)
local notation "V" => harishChandraSpace R F.toFrechet
local notation "e" => R.finiteDimensionalHarishChandraEquiv F

include hF in
private theorem weight_of_cartanSlice_action {v : F.Space} {η : h →ₗ[ℝ] ℂ}
    (hv : ∀ y, F.action (R.cartanSlice h y) v = Complex.exp (η y) • v) :
    (e).symm v ∈ R.compactCartanWeightSpace d η := by
  apply R.mem_compactCartanWeightSpace.mpr
  intro X
  apply (e).injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  have hd := hasDerivAt_action_exp_smul F (hasLieDerivativeFrechet_dπ hF (X : R.lieAlgebra)
    ((e).symm v)) 0
  rw [zero_smul, R.exp_zero, map_one] at hd
  apply hd.unique
  change HasDerivAt (fun t : ℝ => F.action (R.cartanSlice h (t • X)) (e ((e).symm v))) _ 0
  simp_rw [LinearEquiv.apply_symm_apply, hv, map_smul]
  exact (deriv_wall_exp _).smul_const v

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "Xrot" => ((Real.pi / 2 : ℂ) • P.rotationGenerator)

include hF hh hα hb in
set_option maxHeartbeats 1300000 in
private theorem exists_wall_intertwiner (hk : (b : G) ∈ R.maximalCompact) :
    ∃ U : V ≃ₗ[ℂ] V, (∀ y v, d (R.complexExpAdjoint Xrot y) (U v) = U (d y v)) ∧
      ∀ v, ρ ⟨(b : G), hk⟩ (U v) = U (ρ ⟨(b : G), hk⟩ v) := by
  let a : R.maximalCompact := ⟨(b : G), hk⟩
  have hfix : R.harishChandraPair.ad a Xrot = Xrot := by
    rw [R.harishChandraPair_ad, map_smul]
    have he : R.adjoint (b : G) P.positive = P.positive := (P.rankOneWallPositive hh hα hb).property
    have hf : R.adjoint (b : G) (R.daggerLie P.positive) = R.daggerLie P.positive :=
      (P.rankOneWallNegative hh hα hb).property
    have hp : R.pairAdjoint a P.rotationGenerator = P.rotationGenerator := by
      change (Complex.I / 2) ⊗ₜ[ℝ] R.adjoint (b : G) (P.positive + R.daggerLie P.positive) = _
      rw [map_add, he, hf]
      rfl
    rw [hp]
  have hc : ρ a * d Xrot = d Xrot * ρ a := by
    refine LinearMap.ext fun v => ?_
    have hcov := hF.2.2.2.2.2 a Xrot v
    rw [hfix] at hcov
    exact hcov
  let : FiniteDimensional ℂ V := Module.Finite.of_injective (e).toLinearMap (e).injective
  exact exists_intertwiner_commuting d Xrot (ρ a) hc

include hF hα hb in
set_option maxHeartbeats 1800000 in
/-- At a compact wall point the action on a split weight vector is the phase
of the inverse Cayley weight evaluated at any compact logarithm. -/
theorem action_wall_of_splitWeight (hk : (b : G) ∈ R.maximalCompact)
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) {v : F.Space} {η : h →ₗ[ℝ] ℂ}
    (hv : ∀ y, F.action (R.cartanSlice h y) v = Complex.exp (η y) • v) :
    F.action (b : G) v = Complex.exp (P.inverseCayleyForm hh.1 η x) • v := by
  obtain ⟨U,hU,hbU⟩ := exists_wall_intertwiner hF P hh hα hb hk
  have hw := weight_of_cartanSlice_action hF hv
  have hw' : U ((e).symm v) ∈ R.compactCartanWeightSpace d (P.inverseCayleyForm hh.1 η) := by
    apply (R.mem_compactCartanWeightSpace_iff_complex).mpr
    intro Y
    obtain ⟨Z,rfl⟩ := (P.inverseCayleyComplexEquiv hh.1).surjective Y
    erw [P.inverseCayleyForm_apply hh.1 η Z]
    exact (hU Z ((e).symm v)).trans (by
      rw [(R.mem_compactCartanWeightSpace_iff_complex.mp hw) Z, map_smul])
  have he := finiteDimensionalAction_exp_of_mem_weight hF hw' x
  rw [hx] at he
  let a : R.maximalCompact := ⟨(b : G), hk⟩
  have hv' : ρ a ((e).symm v) = Complex.exp (P.inverseCayleyForm hh.1 η x) • (e).symm v := by
    apply U.injective
    rw [← hbU, map_smul]
    apply (e).injective
    rw [map_smul]
    exact (hF.1 a _).trans he
  have h := congrArg (e) hv'
  rw [map_smul, LinearEquiv.apply_symm_apply] at h
  have ha : e (ρ a ((e).symm v)) = F.action (b : G) v := by
    exact (hF.1 a _).trans (congrArg (F.action (b : G)) ((e).apply_symm_apply v))
  exact ha.symm.trans h

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H

/-- Tensor phase obtained by transporting the difference of the two Weyl
exponents to the compact Cartan and evaluating at a logarithm. -/
def wallTensorPhase (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (x : k) (w : W) : ℂ :=
  Complex.exp (P.inverseCayleyForm hh.1 (wallShiftWeight Λ₀ Λ₁ w) x)

include hF hα hb in
set_option maxHeartbeats 1300000 in
theorem wallShiftFactor_eq_phase (hk : (b : G) ∈ R.maximalCompact)
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G))
    {J : Type i} [Fintype J] (f : Module.Basis J ℂ F.Space) (wt : J → h →ₗ[ℝ] ℂ)
    (hwt : ∀ (y : h) i, F.action (R.cartanSlice h y) (f i) = Complex.exp (wt i y) • f i)
    {Λ₀ Λ₁ : H →ₗ[ℂ] ℂ} (hs : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm h (wt i)))
    (w : W) : R.wallShiftFactor (F := F) b f wt hs w = P.wallTensorPhase hh Λ₀ Λ₁ x w := by
  unfold wallShiftFactor wallTensorPhase
  let j := (hs w⁻¹).choose
  rw [wallShiftWeight_eq wt hs w]
  change f.coord j (F.action (b : G) (f j)) = _
  exact coord_eigenvalue f j (action_wall_of_splitWeight hF P hh hα hb hk x hx (fun y => hwt y j))

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
