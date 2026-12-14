import Langlands.Representation.RealReductive.TranslatedSplitWall
import Langlands.Representation.RealReductive.RealCartanRootReflection

/-! # Reflection invariance of the tensor factor at a compact wall point -/

open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

open scoped TensorProduct
open private trace_finiteDimensionalMatrix_conj trace_finiteDimensionalMatrix_mul_cartanSlice from
  Langlands.Representation.RealReductive.RegularCartanTensorProjection

private theorem equal_singleton_coefficients {J L V : Type*} [Fintype J] [Fintype L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : J → V →ₗ[ℝ] ℂ) (g : L → V →ₗ[ℝ] ℂ) (c : J → ℂ) (d : L → ℂ)
    (he : ∀ x, schmidCartanWallExpansion f c x = schmidCartanWallExpansion g d x)
    (j : J) (l : L) (hf : ∀ k, f k = f j ↔ k = j) (hg : ∀ k, g k = f j ↔ k = l) :
    c j = d l := by
  have h : EqOn (schmidCartanWallExpansion (Sum.elim f g) (Sum.elim c 0))
      (schmidCartanWallExpansion (Sum.elim f g) (Sum.elim 0 d)) univ := by
    intro x _
    simpa [schmidCartanWallExpansion, Fintype.sum_sum_type] using he x
  have hj := schmidCartanWallExpansion_fiber_sum_eq_of_eqOn _ _ _ isOpen_univ univ_nonempty h
    (Sum.inl j)
  simpa [Finset.sum_filter, Fintype.sum_sum_type, hf, hg] using hj

variable {h : LieSubalgebra ℝ R.lieAlgebra}
  {F : HilbertRepresentation.{v,w} G} [FiniteDimensional ℂ F.Space]
  {J : Type i} [Fintype J] (e : Module.Basis J ℂ F.Space) (wt : J → h →ₗ[ℝ] ℂ)
  {Λ₀ Λ₁ : (R.cartanSliceSubalgebra h) →ₗ[ℂ] ℂ}
local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "C(" x ")" => R.cartanSliceEquiv h ((1 : ℂ) ⊗ₜ[ℝ] x)

/-- The selected weight of the finite tensor factor, in real Cartan coordinates. -/
def wallShiftWeight (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (w : W) : h →ₗ[ℝ] ℂ :=
  R.cartanSliceRestrictForm h (w.val.symm (Λ₀ - Λ₁))

omit [Fintype J] in
theorem wallShiftWeight_eq (hs : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm h (wt i)))
    (w : W) : wallShiftWeight Λ₀ Λ₁ w = wt (hs w⁻¹).choose := by
  let j := (hs w⁻¹).choose
  have hj : w.val.symm Λ₁ + R.cartanSliceForm h (wt j) = w.val.symm Λ₀ :=
    (hs w⁻¹).choose_spec.1
  ext1 x
  change w.val.symm (Λ₀ - Λ₁) C(x) = wt j x
  rw [map_sub, ← hj, add_sub_cancel_left, R.cartanSliceForm_apply_equiv,
    LinearMap.liftBaseChange_tmul, one_smul]

omit [Fintype J] in
set_option maxHeartbeats 1000000 in
theorem eq_wallShiftWeight_iff
    (hs : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm h (wt i))) (w : W) (j : J) :
    wt j = wallShiftWeight Λ₀ Λ₁ w ↔ j = (hs w⁻¹).choose := by
  rw [wallShiftWeight_eq (R := R) (h := h) wt hs w]
  refine ⟨fun hj => (hs w⁻¹).choose_spec.2 j ⟨w, ?_⟩, fun hj => congrArg wt hj⟩
  have he : w.val.symm Λ₁ + R.cartanSliceForm h (wt (hs w⁻¹).choose) = w.val.symm Λ₀ :=
    (hs w⁻¹).choose_spec.1
  change w.val (w.val.symm Λ₁ + R.cartanSliceForm h (wt j)) = Λ₀
  rw [hj, he, LinearEquiv.apply_symm_apply]

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

/-- Reflection on the real Cartan along the coroot of the triple. -/
def splitWallReflection : h →ₗ[ℝ] h :=
  LinearMap.id - (Complex.reLm.comp α).smulRight P.coroot

theorem splitWallReflection_involutive : Function.Involutive P.splitWallReflection := by
  intro x
  let a := Complex.reLm.comp α
  have ha : a P.coroot = 2 := P.coroot_value
  change x - a x • P.coroot - a (x - a x • P.coroot) • P.coroot = x
  rw [map_sub, map_smul, ha, smul_eq_mul, show a x - a x * 2 = -a x by ring, neg_smul]
  abel

set_option maxHeartbeats 1200000 in
theorem wallShiftWeight_partner (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (w : W) :
    wallShiftWeight Λ₀ Λ₁ (P.wallPartner hα w) =
      (wallShiftWeight Λ₀ Λ₁ w).comp P.splitWallReflection := by
  let r := P.wallReflectionRoot hα
  ext1 x
  change (w * r.reflection).val.symm (Λ₀ - Λ₁) C(x) =
    wallShiftWeight Λ₀ Λ₁ w (x - (α x).re • P.coroot)
  have ha : r.root C(x) = ((α x).re : ℂ) := by
    change R.cartanSliceForm h α C(x) = _
    rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]
    exact Complex.ext (by simp) (by simp [hα.2])
  rw [r.inverse_orbit_mul_reflection, r.reflection_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, ha, smul_eq_mul, map_sub (wallShiftWeight Λ₀ Λ₁ w), map_smul,
    Complex.real_smul, mul_comm]
  rfl

include hh hb in
set_option maxHeartbeats 2600000 in
theorem wallShiftFactor_partner (hk : (b : G) ∈ R.maximalCompact)
    (hwt : ∀ (y : h) i, F.action (R.cartanSlice h y) (e i) = Complex.exp (wt i y) • e i)
    (hs : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm h (wt i))) (w : W) :
    R.wallShiftFactor (F := F) b e wt hs (P.wallPartner hα w) =
      R.wallShiftFactor (F := F) b e wt hs w := by
  let s := P.splitWallReflection
  let n := P.reflectionRepresentative
  have hn : n * (b : G) * n⁻¹ = (b : G) :=
    P.reflectionRepresentative_conj_eq_of_adjoint_positive_eq hk (P.rankOneWallPositive hh hα hb).property
  have hc (x : h) : n * ((b : G) * R.cartanSlice h x) * n⁻¹ = (b : G) * R.cartanSlice h (s x) := by
    have he : n * R.cartanSlice h x * n⁻¹ = R.cartanSlice h (s x) := by
      change n * R.exp x * n⁻¹ = R.exp (x.val - (α x).re • P.coroot.val)
      rw [← R.exp_adjoint_eq, P.adjoint_reflectionRepresentative]
    conv_rhs => rw [← he, ← hn]
    group
  let d (j : J) := e.coord j (F.action (b : G) (e j))
  have he (x : h) : schmidCartanWallExpansion wt d x =
      schmidCartanWallExpansion (fun i => (wt i).comp s) d x := by
    have ht := trace_finiteDimensionalMatrix_conj (F := F) ((b : G) * R.cartanSlice h x) n
    rw [hc, trace_finiteDimensionalMatrix_mul_cartanSlice R (F := F) e wt hwt,
      trace_finiteDimensionalMatrix_mul_cartanSlice R (F := F) e wt hwt] at ht
    exact ht.symm
  let v := P.wallPartner hα w
  have hv := wallShiftWeight_eq (R := R) (h := h) wt hs v
  have hv' : wt (hs v⁻¹).choose = (wallShiftWeight Λ₀ Λ₁ w).comp s :=
    hv.symm.trans (P.wallShiftWeight_partner hα Λ₀ Λ₁ w)
  refine equal_singleton_coefficients _ _ d d he (hs v⁻¹).choose (hs w⁻¹).choose ?_ ?_
  · intro j
    refine Iff.trans ?_ (eq_wallShiftWeight_iff (R := R) wt hs v j)
    rw [hv]
  · intro j
    refine Iff.trans ?_ (eq_wallShiftWeight_iff (R := R) wt hs w j)
    rw [hv']
    exact ⟨fun hj => LinearMap.ext fun x => by
      obtain ⟨y,rfl⟩ := P.splitWallReflection_involutive.surjective x
      exact LinearMap.congr_fun hj y, fun hj => by rw [hj]⟩

local notation "K" => R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))

include hb in
set_option maxHeartbeats 1500000 in
/-- The selected diagonal factors may be applied before taking the difference
of the two compact coefficients. The cut is still on the seed rate. -/
theorem splitWallCoefficient_mul_wallShiftFactor (hk : (b : G) ∈ R.maximalCompact)
    (hwt : ∀ (y : h) i, F.action (R.cartanSlice h y) (e i) = Complex.exp (wt i y) • e i)
    (hs : IsUniqueWallShift W Λ₀ Λ₁ (fun i => R.cartanSliceForm h (wt i)))
    (Λ : h →ₗ[ℝ] ℂ) {X : H} (B : SortedWeightBasis H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (C' : WeightBasis K) (c : W → ℂ) (w : W) :
    P.splitWallCoefficient hh hα Λ B C B' C' b c w * R.wallShiftFactor (F := F) b e wt hs w =
      P.splitWallCoefficient hh hα Λ B C B' C' b
        (fun v => c v * R.wallShiftFactor (F := F) b e wt hs v) w := by
  have he := wallShiftFactor_partner e wt P hh hα hb hk hwt hs w
  simp only [splitWallCoefficient, he, ← sub_mul, mul_assoc, ite_mul, zero_mul]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
