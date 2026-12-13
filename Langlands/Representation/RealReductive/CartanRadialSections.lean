import Langlands.Representation.RealReductive.CartanCentralAverage
import Langlands.Representation.RealReductive.CartanResidualWords
import Langlands.Representation.RealReductive.CompactCartanSliceRoots
import Langlands.Representation.RealReductive.RegularCartanNumerator
import Langlands.Representation.RealReductive.CompactCartanSliceChamber
import Langlands.Representation.Archimedean.CartanRadialChamber
import Langlands.Representation.Archimedean.CartanRadialWeyl

/-! # The central action on regular conjugation averages in a compact Cartan chart -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section

open Langlands.Archimedean Langlands.Analysis Langlands.Geometry.Manifold
  Langlands.LinearLieGroup MeasureTheory Set Filter Langlands.Algebra.HarishChandra
  Langlands.Analysis.SmoothCartesianGerm
open scoped Manifold ContDiff Topology TensorProduct Langlands.Analysis.SmoothCartesianGerm

namespace Langlands.RealReductive.RealReductiveGroup.CompactCartanSliceBasis

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀)

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ U
local notation "Test" => ManifoldTestFunction I G
local notation "D" => rightRegularTestEnvelopingAction (E := R.lieAlgebra) (G := G)
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv 𝔱)
local notation "ρ" => B.toWeightBasis.rho (R.cartanSliceChamber 𝔱 X₀)

open CartanRadial

/-- The same residual words work for all translates and all tests. -/
theorem exists_word_expansion (ht : R.IsCompactCartan 𝔱) :
    ∃ (l : ℕ) (u : Fin l → List 𝔱), ∀ w : List 𝔱, ∃ z : Fin l → Z,
      wordSymbol w = ∑ j, wordSymbol (u j) * cartanRadialSymbol B.basis ρ e (z j) := by
  let hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht.1
  let : Finite (rootReflectionGroup (R.cartanSliceSubalgebra 𝔱)) := hC.finite_rootReflectionGroup
  obtain ⟨l, u, hu⟩ := exists_residual_words (cartanSliceWeylAction e)
    (cartanRadialSymbol B.basis ρ e)
    (exists_cartanRadialSymbol_of_weylInvariant hC B.isRealRegular B.basis B.toWeightBasis e)
  exact ⟨l, u, fun w => hu (wordSymbol w)⟩

variable (b : G)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

set_option maxHeartbeats 1500000 in
/-- On an open regular chart with locally compact sets of conjugators, multiplying
by the chamber denominator turns central differentiation of the test into the
constant-coefficient symbol acting on the smooth section. -/
theorem exists_radial_sections (ht : R.IsCompactCartan 𝔱)
    (hI : R.IsInnerType) (hfix : ∀ Y ∈ 𝔱, R.adjoint b Y = Y)
    {V : Set 𝔱} (hV : IsOpen V)
    (hr : ∀ x ∈ V, R.IsRegular (b * R.cartanSlice 𝔱 x))
    (hp : ∀ x ∈ V, ∀ K : Set G, IsCompact K → ∃ T : Set G, IsCompact T ∧
      ∀ᶠ y in 𝓝 (b * R.cartanSlice 𝔱 x), ∀ g : G, g⁻¹ * y * g ∈ K → g ∈ T) :
    ∃ m : Test → smoothSections hV,
      (∀ f x, x ∈ V → sectionEvaluation hV (m f) x =
        cartanChamberDenominator B.basis ρ e (R.cartanSliceAdjointEigenvalue B.basis b) x *
          ∫ g, f.val (g⁻¹ * (b * R.cartanSlice 𝔱 x) * g) ∂μ) ∧
      ∀ (z : Z) (f : Test), cartanRadialSymbol B.basis ρ e z • m f = m (D z.val f) := by
  let : T2Space G := R.t2Space
  obtain ⟨a, hbase, ha, hH, hw⟩ := R.exists_cartanSliceTwist_of_regular 𝔱 B.basis ht.1 b
    (R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix) hr
  have hbase' : a = R.cartanSliceAdjointEigenvalue B.basis b := by
    funext i
    apply smul_left_injective ℂ (B.basis.b.ne_zero i)
    exact (hbase i).symm.trans
      (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue ht.1 hfix B.basis i)
  rw [← hbase']
  let s (x : 𝔱) := b * R.cartanSlice 𝔱 x
  have hs : ContMDiff 𝓘(ℝ, 𝔱) I ∞ s := contMDiff_const.mul (R.contMDiff_cartanSlice 𝔱)
  let den := cartanChamberDenominator B.basis ρ e a
  have hden := contDiff_cartanChamberDenominator B.basis ρ e a
  have hsmooth (q : Test) : ContDiff ℝ ∞ (fun x => q.val (s x)) :=
    contMDiff_iff_contDiff.mp (q.contMDiff.comp hs)
  let num (f : Test) (x : 𝔱) := den x * ∫ g, f.val (g⁻¹ * s x * g) ∂μ
  have hnum (f : Test) : ContDiffOn ℝ ∞ (num f) V := by
    intro x hx
    obtain ⟨q, _, hq, _⟩ := R.exists_local_central_average μ hI (s x) (hp x hx) 0 f
    apply ContDiffAt.contDiffWithinAt
    apply (hden.mul (hsmooth q)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hq.symm.comp_tendsto (hs.continuous.tendsto x)] with y hy
    exact congrArg (den y * ·) hy
  let m := fun f => sectionOfFunction hV (num f) (hnum f)
  have hm (f : Test) := sectionEvaluation_sectionOfFunction hV (num f) (hnum f)
  refine ⟨m, fun f _ hx => hm f hx, fun z f => ?_⟩
  apply eq_of_eqOn_sectionEvaluation hV
  intro x hx
  rw [sectionEvaluation_smul hV _ (m f) hx]
  refine Eq.trans ?_ ((hm (D z.val f) hx).symm)
  change eval x (symmetricDifferential x (cartanRadialSymbol B.basis ρ e z)
    (ofFunction (num f) ((hnum f).contDiffAt (hV.mem_nhds hx)))) = _
  obtain ⟨q, hinv, hq, hz⟩ := R.exists_local_central_average μ hI (s x) (hp x hx) z f
  let Q := rightEnvelopingSliceEvaluation s hs x q
  let d := ofFunction den (hden.contDiffAt (x := x))
  have hQ : Q 1 = ofFunction (fun y => q.val (s y)) (hsmooth q).contDiffAt := by
    dsimp only [Q, rightEnvelopingSliceEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
    apply ofFunction_eq_iff.mpr
    rw [map_one, Module.End.one_apply]
    exact EventuallyEq.rfl
  have hG : d * Q 1 = ofFunction (num f) ((hnum f).contDiffAt (hV.mem_nhds hx)) := by
    rw [hQ]
    change ofFunction _ ((hden.contDiffAt (x := x)).mul (hsmooth q).contDiffAt) = _
    apply ofFunction_eq_iff.mpr
    filter_upwards [hq.comp_tendsto (hs.continuous.tendsto x)] with y hy
    exact congrArg (den y * ·) hy
  have hrad : eval x (d * Q z.val) =
      eval x (symmetricDifferential x (cartanRadialSymbol B.basis ρ e z) (d * Q 1)) :=
    rightEnvelopingSliceEvaluation_center_mul_denominator_at B.basis
      (R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht.1) B.isRealRegular ρ (R.cartanSlice 𝔱)
      (R.contMDiff_cartanSlice 𝔱) (R.cartanSlice_zero 𝔱) (R.cartanSlice_add 𝔱 ht.1) e
      (R.baseChange_sliceTangent_cartanSlice 𝔱) b a x
      (ha x hx) (hH x) (hw x) q hinv z
  rw [← hG, ← hrad, map_mul]
  exact congrArg (den x * ·) hz.eq_of_nhds

end Langlands.RealReductive.RealReductiveGroup.CompactCartanSliceBasis
