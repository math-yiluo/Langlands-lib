import Langlands.Representation.RealReductive.SingularCartanChamber
import Langlands.Representation.RealReductive.SignedCartanNumerator

/-! # Minimal Cartan support for singular exponential numerators -/
noncomputable section
open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Filter
open scoped Classical ContDiff Manifold TensorProduct Topology
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "S" => (h.toSubmodule ⊓ R.pSpace)
local notation "ι" => R.splitCartanInclusion h
local notation "D" => (H →ₗ[ℂ] ℂ)

/-- Vanishing on every regular element fixing a given Cartan pointwise. -/
def VanishesOnRegularCartan (R : RealReductiveGroup A G) (h : LieSubalgebra ℝ R.lieAlgebra)
    (θ : G → ℂ) : Prop :=
  ∀ g, R.IsRegular g → (∀ Y ∈ h, R.adjoint g Y = Y) → θ g = 0

variable [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X₀ : R.cartanSliceSubalgebra h} {B : SortedWeightBasis (R.cartanSliceSubalgebra h) X₀} {C : WeightBasis (R.cartanSliceSubalgebra h)}
  {θ : G → ℂ} {k l b : R.cartanSubgroup h} {K : h} {d : ↥(h.toSubmodule ⊓ R.pSpace)}
  {t : Finset (h →ₗ[ℝ] ℂ)}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
local notation "V" => rankOneRootKernel α
local notation "F" => P.inverseCayleyCartan (And.left hh)
local notation "j" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)

omit [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem split_reindex_singular [Fintype W] (ν : D) (hr : ∀ w : W, (w.val ν P.sliceCoroot).im = 0)
    (c : W → ℂ) (p : V × ℝ) :
    schmidCartanWallExpansion (fun w : W => R.cartanSliceRestrictForm h (w.val ν)) c
      (p.1.val + p.2 • P.coroot) = P.wallNumerator ν c 2 p := by
  refine Finset.sum_congr rfl fun w _ => congrArg (fun z => c w * Complex.exp z) ?_
  rw [map_add,map_smul]
  change R.sliceWallWeight α (w.val ν) p.1 + p.2 • (w.val ν P.sliceCoroot) = _
  have he : w.val ν P.sliceCoroot = ((w.val ν P.sliceCoroot).re : ℂ) :=
    Complex.ext rfl (hr w)
  rw [P.sliceSplitRate_normal,Complex.real_smul,he,Complex.ofReal_re]
  push_cast
  ring

open private derivative_unshift from Langlands.Representation.RealReductive.CartanFacetMatching

theorem derivative_zero_of_inverseCayley [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) (hb : R.IsFixedWallBasis k d t)
    (ha : α ∈ t) (hl : R.IsGenericCartanShift k l K)
    (hθ : R.HasRegularCasimirRepresentative θ) (ν : D) (hr : ∀ w : W, (w.val ν P.sliceCoroot).im = 0)
    (hi : R.VanishesOnRegularCartan F θ)
    (hloc : R.HasRegularCartanNumerators B C θ (fun w : W => w.val ν)) (c : W → ℂ)
    (hc : ∀ Y ∈ R.fixedOpenChamber k d, R.HasBasedCartanExpansion B C k θ
      (fun w : W => w.val ν) (K + ι Y) c) :
    ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, R.sliceWallDerivative P ν c x = 0 := by
  obtain ⟨Z,hz,hp⟩ := hb.facet α ha
  have hf : R.IsFixedCartanFacet t α Z := ⟨ha,hz,hp⟩
  obtain ⟨b,he,hw⟩ := hf.exists_rankOneCartanWall hb h₀ hh hg hl.mem hl.roots
  have hs := P.split_expansion_at_facet h₀ hh hb hf hl he hw hloc hc
  have hs' := hs.mono fun p h h' => (h h').trans (P.split_reindex_singular ν hr _ p)
  have hα := (hb.positive α ha).1.1
  have hab : R.IsFixedRealRoot b α := ⟨hα, Units.ext ((hw α hα.1).mpr (Or.inl rfl))⟩
  let b' : R.cartanSubgroup F := ⟨b, P.mem_cartanSubgroup_inverseCayley hh hab⟩
  have ht := P.isThetaStableCartan_inverseCayleyCartan hh
  have hS := R.isSplitCartan_cartanSliceSubalgebra _ ht.1
  obtain ⟨C'⟩ := hS.nonempty_weightBasis
  obtain ⟨X',hX'⟩ := C'.exists_isRealRegular
  obtain ⟨B'⟩ := hS.nonempty_sortedWeightBasis hX'
  let y (p : V × ℝ) := j p.1 + p.2 • N
  have hreg := (P.isCartanWallChart_compact hh hα hw (b' := b') rfl).regular h₀ ht
  have hk : ∀ᶠ p in 𝓝 (0 : V × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B' C' b' (y p) * θ ((b' : G) * R.cartanSlice F (y p)) =
        P.wallNumerator ν 0 (2 * Complex.I) p := by
    filter_upwards [hreg] with p hr'
    intro h
    rw [hi _ (hr' h.ne') (R.adjoint_mul_cartanSlice_fixes ht.1 (R.mem_cartanSubgroup.mp b'.property) (y p))]
    simp [wallNumerator]
  obtain ⟨u,_,hu⟩ := P.sliceWallDerivative_matching hh hα hw h₀ ht B C B' C' b' rfl y
    (fun p => rfl) hθ ν _ 0 hs' hk
  have hx : (α (K + ι Z)).re = 0 := by
    rw [map_add, Complex.add_re, cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hα.1 K hl.compact,
      zero_add]
    exact hz
  obtain ⟨a,ha',U,hU,hne,hu'⟩ := derivative_unshift P (C.rho X₀) ν c 0 u ⟨K + ι Z,hx⟩ hu
  have heq : a = 0 := funext fun w => Classical.byContradiction fun hw => ha' w hw rfl
  refine ⟨U,hU,hne,fun x hx => (hu' hx).trans ?_⟩
  simp [heq,sliceWallDerivative,schmidCartanNormalDerivative_eq_wallExpansion,schmidCartanWallExpansion]

end RealCartanRootTriple

/-- On a Cartan supporting a nonzero value but with all inverse Cayley neighbors
vanishing, a Weyl exponent must have zero real split rate. -/
theorem exists_zero_rate_of_ne_zero [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan h) (ν : D)
    (hr : ∀ {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α) (w : W),
      (w.val ν P.sliceCoroot).im = 0)
    (hbound : R.HasPolynomialWeylBound θ) (hcas : R.HasRegularCasimirRepresentative θ)
    (hloc : R.HasRegularCartanNumerators B C θ (fun w : W => w.val ν))
    (hi : ∀ {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α),
      R.VanishesOnRegularCartan (P.inverseCayleyCartan hh.1) θ)
    (hk : (k : G) ∈ R.maximalCompact) (hg : R.IsRegular ((k : G) * R.exp d.val))
    (hne : θ ((k : G) * R.exp d.val) ≠ 0) : ∃ w : W, R.sliceSplitRate (w.val ν) = 0 := by
  obtain ⟨c, hc⟩ := hloc.slice hh.1 k (ι d) hg
  obtain ⟨t, hb⟩ := exists_fixedWallBasis hh k d
  let P (i : t) := Classical.choice (R.nonempty_realCartanRootTriple hh (hb.positive _ i.property).1.1)
  have hch := hb.chamber hh (fun _ ha => ha.split_ne_zero h₀ hh hg) P
  let a := Complex.exp (R.cartanSliceRestrictForm h (C.rho X₀) (ι d))
  let c' := R.cartanChamberCoefficient ν c (ι d) a
  have hbase : R.HasBasedCartanExpansion B C k θ (fun w : W => w.val ν) (ι d) c' :=
    HasCartanSliceNumerator.based (b := k) (x := ι d) (C := C) hh.1 hc
  obtain ⟨K, l, hl, hgen⟩ := hbase.exists_generic_shift h₀ hh hk hg hloc
  have hgrowth := (hb.hasChamberRayGrowth B C h₀ hh hk hg hbound (hloc.slice hh.1 k) hc).translate (ι d) a
  have hv := fun i : t => (P i).derivative_zero_of_inverseCayley hh h₀ hg hb i.property hl
    hcas ν (hr (P i)) (hi (P i)) hloc c' hgen
  have hden : R.cartanSliceDenominator B C k (ι d) ≠ 0 := by
    suffices (R.cartanSliceDenominator B C k (ι d))^2 ≠ 0 by exact fun e => this (by simp [e])
    rw [R.cartanSliceDenominator_sq B C k h₀ hh (ι d)]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (Units.ne_zero _))
      (Complex.ofReal_ne_zero.mpr hg)
  by_contra hn
  apply mul_ne_zero hden hne
  refine hbase.self_of_nhds.trans ?_
  unfold schmidCartanWallExpansion
  rw [← sum_cartanOrbitCoefficient (R := R) (h := h) ν c'
    (fun m => Complex.exp (R.cartanSliceRestrictForm h m (ι d)))]
  apply Finset.sum_eq_zero
  intro μ _
  apply mul_eq_zero_of_left
  by_contra hm
  have hz := hch.zero_rate hh ν c' hgrowth hv μ.property hm
  obtain ⟨w,hw⟩ := μ.property
  exact hn ⟨w, (congrArg (fun m : D => R.sliceSplitRate m) hw).trans hz⟩

end Langlands.RealReductive.RealReductiveGroup
