import Langlands.Covering.CentralCoverSliceLocality
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.LinearAlgebra.Complex.Module

/-! # The Fréchet spaces of uniform moderate growth on a covering as locally convex spaces

For a covering map `π : E → G(𝔸)`, the derivatives of a function on `E` do not depend on the
archimedean slices on which they are computed, so every weighted derivative defining the
topology of `UniformGrowthFrechetSpace` is complex linear. Hence the seminorm topology makes
`UniformGrowthFrechetSpace` a Hausdorff locally convex topological vector space over `ℂ`
(Bernstein–Lapid §7.1 on the covering), and evaluation at a point of `E` is a continuous
linear form. Hausdorffness and continuity of evaluation hold for every homomorphism `π`: the
weighted derivative of the unit of the enveloping algebra is the function divided by the
weight. The other three properties are stated for covering maps, as theorems to be installed
as local instances. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicEnvelopingAlgebra AdelicDifferentialCommutator InfinitePlotSmoothFunctions)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]

section Slices

variable {π : E →* AdelicGroupPoints F G} {e : E}

/-- The sum of slices of two functions at a point is a slice of their sum. -/
theorem IsArchimedeanSlice.add {φ ψ : E → ℂ} {h k : InfiniteAdelicGroupPoints F G → ℂ}
    (hh : IsArchimedeanSlice π φ e h) (hk : IsArchimedeanSlice π ψ e k) :
    IsArchimedeanSlice π (φ + ψ) e (h + k) := by
  filter_upwards [hh, hk] with y hy₁ hy₂ x hx
  simp only [Pi.add_apply, hy₁ x hx, hy₂ x hx]

/-- A multiple of a slice of a function at a point is a slice of the multiple. -/
theorem IsArchimedeanSlice.smul {φ : E → ℂ} {h : InfiniteAdelicGroupPoints F G → ℂ}
    (c : ℂ) (hh : IsArchimedeanSlice π φ e h) :
    IsArchimedeanSlice π (c • φ) e (c • h) := by
  filter_upwards [hh] with y hy x hx
  simp only [Pi.smul_apply, hy x hx]

/-- The value of a slice at the identity is the value of the function at the point. -/
theorem IsArchimedeanSlice.apply_one {φ : E → ℂ} {h : InfiniteAdelicGroupPoints F G → ℂ}
    (hh : IsArchimedeanSlice π φ e h) : h 1 = φ e := by
  have h1 := hh.self_of_nhds 1 (by rw [map_one, map_one])
  rw [mul_one] at h1
  exact h1.symm

end Slices

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
  (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L

theorem UniformGrowthFrechetSpace.toFun_add (f g : 𝔉) :
    UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f + g) =
      UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f +
        UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L g :=
  rfl

theorem UniformGrowthFrechetSpace.toFun_smul (c : ℂ) (f : 𝔉) :
    UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (c • f) =
      c • UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f :=
  rfl

theorem UniformGrowthFrechetSpace.toFun_injective :
    Function.Injective (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L) :=
  fun _ _ h => Subtype.ext h

/-- The chosen slices of an element are archimedean slices of its function. -/
theorem sliceFamily_isArchimedeanSlice (f : 𝔉) (e : E) :
    IsArchimedeanSlice π (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f) e
      (sliceFamily hsmooth hcalc rho π σ hN hrho R L f e).val :=
  (Classical.choose_spec
    (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.2).1 e

theorem weightedDerivative_apply (a : UEA) (f : 𝔉) (e : E) :
    weightedDerivative hsmooth hcalc rho π σ hN hrho R L a f e =
      (plotSmoothEnvelopingAction F G hsmooth hcalc a
        (sliceFamily hsmooth hcalc rho π σ hN hrho R L f e)).val 1 *
        ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ)⁻¹ :=
  rfl

/-- For a covering map, the weighted derivative may be computed on any archimedean slice. -/
theorem weightedDerivative_apply_of_isArchimedeanSlice (hπ : IsCoveringMap π) (a : UEA)
    (f : 𝔉) (e : E) {h : InfinitePlotSmoothFunctions F G}
    (hh : IsArchimedeanSlice π
      (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f) e h.val) :
    weightedDerivative hsmooth hcalc rho π σ hN hrho R L a f e =
      (plotSmoothEnvelopingAction F G hsmooth hcalc a h).val 1 *
        ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ)⁻¹ := by
  rw [weightedDerivative_apply, plotSmoothEnvelopingAction_slice_eq hcalc hπ
    (sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L f e) hh]

/-- The weighted derivative along the unit is the function divided by the weight. -/
theorem weightedDerivative_one_apply (f : 𝔉) (e : E) :
    weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 f e =
      UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f e *
        ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ)⁻¹ := by
  rw [weightedDerivative_apply, map_one, Module.End.one_apply,
    (sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L f e).apply_one]

theorem continuous_weightedDerivative (a : UEA) :
    Continuous (weightedDerivative hsmooth hcalc rho π σ hN hrho R L a) :=
  continuous_iInf_dom continuous_induced_dom

/-- For a covering map, the weighted derivative along `a` as a complex linear map into the
bounded functions on the covering. -/
def weightedDerivativeLinearMap (hπ : IsCoveringMap π) (a : UEA) :
    𝔉 →ₗ[ℂ] lp (fun _ : E => ℂ) ∞ where
  toFun := weightedDerivative hsmooth hcalc rho π σ hN hrho R L a
  map_add' f g := by
    ext e
    have hs : IsArchimedeanSlice π
        (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f + g)) e
        (sliceFamily hsmooth hcalc rho π σ hN hrho R L f e +
          sliceFamily hsmooth hcalc rho π σ hN hrho R L g e).val :=
      IsArchimedeanSlice.add (sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L f e)
        (sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L g e)
    rw [lp.coeFn_add, Pi.add_apply,
      weightedDerivative_apply_of_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L hπ a
        (f + g) e (h := sliceFamily hsmooth hcalc rho π σ hN hrho R L f e +
          sliceFamily hsmooth hcalc rho π σ hN hrho R L g e) hs,
      weightedDerivative_apply, weightedDerivative_apply, ← add_mul, map_add]
    rfl
  map_smul' c f := by
    ext e
    have hs : IsArchimedeanSlice π
        (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (c • f)) e
        (c • sliceFamily hsmooth hcalc rho π σ hN hrho R L f e).val :=
      IsArchimedeanSlice.smul c
        (sliceFamily_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L f e)
    rw [lp.coeFn_smul, Pi.smul_apply,
      weightedDerivative_apply_of_isArchimedeanSlice hsmooth hcalc rho π σ hN hrho R L hπ a
        (c • f) e (h := c • sliceFamily hsmooth hcalc rho π σ hN hrho R L f e) hs,
      weightedDerivative_apply, RingHom.id_apply, smul_eq_mul, ← mul_assoc, map_smul]
    rfl

/-- For a covering map, the weighted derivative along `a` as a continuous linear map into
the bounded functions on the covering. -/
def weightedDerivativeCLM (hπ : IsCoveringMap π) (a : UEA) :
    𝔉 →L[ℂ] lp (fun _ : E => ℂ) ∞ where
  toLinearMap := weightedDerivativeLinearMap hsmooth hcalc rho π σ hN hrho R L hπ a
  cont := continuous_weightedDerivative hsmooth hcalc rho π σ hN hrho R L a

theorem weightedDerivativeCLM_apply (hπ : IsCoveringMap π) (a : UEA) (f : 𝔉) :
    weightedDerivativeCLM hsmooth hcalc rho π σ hN hrho R L hπ a f =
      weightedDerivative hsmooth hcalc rho π σ hN hrho R L a f :=
  rfl

/-- For a covering map, `UniformGrowthFrechetSpace` is a topological additive group. -/
theorem UniformGrowthFrechetSpace.isTopologicalAddGroup (hπ : IsCoveringMap π) :
    IsTopologicalAddGroup 𝔉 :=
  isTopologicalAddGroup_iInf fun a =>
    isTopologicalAddGroup_induced (weightedDerivativeLinearMap hsmooth hcalc rho π σ hN hrho R L hπ a)

/-- For a covering map, scalar multiplication on `UniformGrowthFrechetSpace` is continuous. -/
theorem UniformGrowthFrechetSpace.continuousSMul (hπ : IsCoveringMap π) :
    ContinuousSMul ℂ 𝔉 :=
  continuousSMul_iInf fun a =>
    continuousSMul_induced (weightedDerivativeLinearMap hsmooth hcalc rho π σ hN hrho R L hπ a)

/-- For a covering map, `UniformGrowthFrechetSpace` is locally convex. -/
theorem UniformGrowthFrechetSpace.locallyConvexSpace (hπ : IsCoveringMap π) :
    LocallyConvexSpace ℝ 𝔉 :=
  LocallyConvexSpace.iInf fun a => LocallyConvexSpace.induced
    ((weightedDerivativeLinearMap hsmooth hcalc rho π σ hN hrho R L hπ a).restrictScalars ℝ)

theorem toFun_apply_eq_weight_mul (f : 𝔉) (e : E) :
    UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f e =
      ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ) *
        weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 f e := by
  have hpos : 0 < RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R :=
    Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π e)) R
  have hne : ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [weightedDerivative_one_apply, mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]

theorem weightedDerivative_one_injective :
    Function.Injective (weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1) := by
  intro f g h
  apply UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho R L
  funext e
  rw [toFun_apply_eq_weight_mul, toFun_apply_eq_weight_mul, h]

instance : T2Space 𝔉 :=
  T2Space.of_injective_continuous (Y := lp (fun _ : E => ℂ) ∞) (weightedDerivative_one_injective hsmooth hcalc rho π σ hN hrho R L)
    (continuous_weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1)

/-- Evaluation at a point of the covering, a continuous linear form. -/
def UniformGrowthFrechetSpace.evalCLM (e : E) : 𝔉 →L[ℂ] ℂ where
  toFun f := UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hc : Continuous fun f : 𝔉 =>
        ((RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R : ℝ) : ℂ) *
          weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 f e :=
      continuous_const.mul ((lp.evalCLM ℂ (fun _ : E => ℂ) ∞ e).continuous.comp
        (continuous_weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1))
    exact hc.congr fun f => (toFun_apply_eq_weight_mul hsmooth hcalc rho π σ hN hrho R L f e).symm

theorem UniformGrowthFrechetSpace.evalCLM_apply (e : E) (f : 𝔉) :
    UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L e f =
      UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f e :=
  rfl

end Langlands.Covering.CentralCover
