import Langlands.Representation.RealReductive.TemperedSumWallMatching
import Langlands.Representation.RealReductive.LimitSimpleCartanExpansion

/-! # Vanishing from the Cartans admitting an exponent of zero split rate -/
noncomputable section
open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Filter
open scoped Classical ContDiff Manifold TensorProduct Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
local notation "ι" => R.splitCartanInclusion h
local notation "D" => (H →ₗ[ℂ] ℂ)
variable {X₀ : R.cartanSliceSubalgebra h} {B : SortedWeightBasis (R.cartanSliceSubalgebra h) X₀} {C : WeightBasis (R.cartanSliceSubalgebra h)}
  {θ : G → ℂ} {k l b : R.cartanSubgroup h} {K : h} {d : ↥(h.toSubmodule ⊓ R.pSpace)}
  {t : Finset (h →ₗ[ℝ] ℂ)}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
local notation "V" => rankOneRootKernel α
local notation "F" => P.inverseCayleyCartan (And.left hh)
open private split_reindex_singular from Langlands.Representation.RealReductive.SingularCartanFacet
open private scaled_wallNumerator from Langlands.Representation.RealReductive.RealCartanWallNumeratorMatching
open Langlands.HarmonicAnalysis

private theorem sliceWallDerivative_zero_of_matching [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hα : R.IsRealCartanRoot h α) (hb : IsRankOneCartanWall α b)
    (hm : R.HasWeylWallMatching θ) (hi : R.VanishesOnRegularCartan F θ)
    (ν : D) (a : W → ℂ)
    (hs : ∀ᶠ p in 𝓝 (0 : V × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B C b (P.splitWallChart p) *
        θ ((b : G) * R.cartanSlice h (P.splitWallChart p)) = P.wallNumerator ν a 2 p) :
    ∀ᶠ z in 𝓝 (0 : V), R.sliceWallDerivative P ν a z = 0 := by
  have ht := P.isThetaStableCartan_inverseCayleyCartan hh
  let b' := P.compactWallPoint hh hα hb
  have hsr := (P.isCartanWallChart_split hα hb).regular h₀ hh
  have hkr := (P.isCartanWallChart_compact hh hα hb (b' := b') rfl).regular h₀ ht
  obtain ⟨c,hc,hd⟩ := R.exists_denominator_factor_on_positive_ray h₀ hh B C b
    P.splitWallChart.toContinuousLinearEquiv.continuous (hsr.mono fun _ hr ht => hr ht.ne')
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hf : ContDiff ℝ ∞ (fun p => c⁻¹ * P.wallNumerator ν a 2 p) := by
    rw [scaled_wallNumerator P ν a _ h2]
    exact contDiff_schmidCartanWallFormula _ _ _ contDiff_const _ _
  have hmatched : HasMatchingRayValues _ _ := hm P hh hα hb
  have he := hmatched.derivative_eq hf (contDiff_const (c := (0 : ℂ)))
  have hh' : ∀ᶠ z in 𝓝 (0 : V), rankOneWallDerivative (fun p => c⁻¹ * P.wallNumerator ν a 2 p) z =
      rankOneWallDerivative (fun _ => 0) z := by
    apply he
    · filter_upwards [hd,hs] with p hp hs' ht'
      erw [← hs' ht',hp ht']
      rw [mul_assoc c,inv_mul_cancel_left₀ hc]
      rfl
    · filter_upwards [hkr] with p hr ht'
      have hv := hi _ (hr ht'.ne') (R.adjoint_mul_cartanSlice_fixes ht.1
        (R.mem_cartanSubgroup.mp b'.property) (P.compactWallChart hh p))
      unfold weylWeightedValue
      erw [hv,mul_zero]
  refine hh'.mono fun z hz => ?_
  erw [scaled_wallNumerator P ν a _ h2,
    rankOneWallDerivative_schmidCartanWallFormula _ _ _ contDiff_const _ h2] at hz
  have hz' : rankOneWallDerivative (fun _ : V × ℝ => 0) z = 0 := by simp [rankOneWallDerivative]
  exact (mul_eq_zero.mp (hz.trans hz')).resolve_left (mul_ne_zero (inv_ne_zero hc) h2)

open private derivative_unshift from Langlands.Representation.RealReductive.CartanFacetMatching

theorem derivative_zero_of_weylMatching [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) (hb : R.IsFixedWallBasis k d t)
    (ha : α ∈ t) (hl : R.IsGenericCartanShift k l K)
    (hθ : R.HasWeylWallMatching θ) (ν : D) (hr : ∀ w : W, (w.val ν P.sliceCoroot).im = 0)
    (hi : R.VanishesOnRegularCartan F θ)
    (hloc : R.HasRegularCartanNumerators B C θ (fun w : W => w.val ν)) (c : W → ℂ)
    (hc : ∀ Y ∈ R.fixedOpenChamber k d, R.HasBasedCartanExpansion B C k θ
      (fun w : W => w.val ν) (K + ι Y) c) :
    ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, R.sliceWallDerivative P ν c x = 0 := by
  obtain ⟨Z,hz,hp⟩ := hb.facet α ha
  have hf : R.IsFixedCartanFacet t α Z := ⟨ha,hz,hp⟩
  obtain ⟨b,he,hw⟩ := hf.exists_rankOneCartanWall hb h₀ hh hg hl.mem hl.roots
  have hs := P.split_expansion_at_facet h₀ hh hb hf hl he hw hloc hc
  have hs' := hs.mono fun p h h' => (h h').trans (split_reindex_singular P ν hr _ p)
  have hα := (hb.positive α ha).1.1
  have hu := P.sliceWallDerivative_zero_of_matching (B := B) (C := C) hh h₀ hα hw hθ hi ν _ hs'
  have hx : (α (K + ι Z)).re = 0 := by
    rw [map_add, Complex.add_re, cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hα.1 K hl.compact,
      zero_add]
    exact hz
  obtain ⟨a,ha',U,hU,hne,hu'⟩ := derivative_unshift P (C.rho X₀) ν c 0 0 ⟨K + ι Z,hx⟩
    (hu.mono fun z hz => hz.trans (zero_mul _).symm)
  have heq : a = 0 := funext fun w => Classical.byContradiction fun hw => ha' w hw rfl
  refine ⟨U,hU,hne,fun x hx => (hu' hx).trans ?_⟩
  simp [heq,sliceWallDerivative,schmidCartanNormalDerivative_eq_wallExpansion,schmidCartanWallExpansion]

end RealCartanRootTriple
/-- On a Cartan supporting a nonzero value but with all inverse Cayley neighbors
vanishing, a Weyl exponent must have zero real split rate. -/
theorem exists_zero_rate_of_weylMatching [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan h) (ν : D)
    (hr : ∀ {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α) (w : W),
      (w.val ν P.sliceCoroot).im = 0)
    (hbound : R.HasPolynomialWeylBound θ) (hmatch : R.HasWeylWallMatching θ)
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
  have hv := fun i : t => (P i).derivative_zero_of_weylMatching hh h₀ hg hb i.property hl
    hmatch ν (hr (P i)) (hi (P i)) hloc c' hgen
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

/-- Some parameter in the infinitesimal character fiber has zero real part
on the split subspace of this Cartan. -/
def AdmitsZeroSplitRate (R : RealReductiveGroup A G) (h : LieSubalgebra ℝ R.lieAlgebra)
    (hh : R.IsThetaStableCartan h) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∃ μ : h →ₗ[ℝ] ℂ, R.cartanSliceParameterCharacter hh.1 (R.cartanSliceForm h μ) = ξ ∧
    R.sliceSplitRate (R.cartanSliceForm h μ) = 0

open private orbit_form inverse_normal_zero from Langlands.Representation.RealReductive.SingularCartanSupport
variable [ConnectedSpace G]
  {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
  (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
local notation "χ₀" => R.compactCartanCentralCharacter ht hΔ lam

/-- A character with simple expansions and matching vanishes if it vanishes
on each Cartan admitting a parameter of zero split rate. -/
theorem vanishesOnRegularCartan_of_zero_rate_tests
    (hr : ∀ (b : LieSubalgebra ℝ R.lieAlgebra) (hb : R.IsThetaStableCartan b)
      (μ : b →ₗ[ℝ] ℂ), R.cartanSliceParameterCharacter hb.1 (R.cartanSliceForm b μ) = χ₀ →
      ∀ {α : b →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple b α), (R.cartanSliceForm b μ P.sliceCoroot).im = 0)
    (hx : R.HasPolynomialCartanExpansions θ χ₀) (hm : R.HasWeylWallMatching θ)
    (hv : ∀ (b : LieSubalgebra ℝ R.lieAlgebra) (hb : R.IsThetaStableCartan b),
      R.AdmitsZeroSplitRate b hb χ₀ → R.VanishesOnRegularCartan b θ)
    (hh : R.IsThetaStableCartan h) : R.VanishesOnRegularCartan h θ := by
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hI := R.isInnerType_of_connectedSpace
  induction h using WellFounded.induction (measure (fun h : LieSubalgebra ℝ R.lieAlgebra =>
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace))).wf with
  | h b ih =>
    intro g hg hf
    by_contra hn
    let g₀ : R.zeroGroup := ⟨g,by rw [h₀]; exact Subgroup.mem_top g⟩
    let y : R.cartanSubgroup b := ⟨g₀,R.mem_cartanSubgroup.mpr hf⟩
    obtain ⟨e,he⟩ := R.exists_cartanSubgroupPolar hh
    obtain ⟨⟨k,X⟩,hy⟩ := e.surjective y
    let l : R.cartanSubgroup b := ⟨k.val,k.property.1⟩
    let d : ↥(b.toSubmodule ⊓ R.pSpace) := ⟨X.val,X.property.1,X.property.2.1⟩
    have heq : (l : G) * R.exp d.val = g := (he k X).symm.trans (congrArg (fun z : R.cartanSubgroup b => (z : G)) hy)
    let D₀ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ ℂ := 0
    obtain ⟨τ,hτ⟩ := R.exists_cartanWeightTransport hI ht hΔ hh D₀
    let ν := R.cartanSliceForm b (τ lam)
    have hS := R.isSplitCartan_cartanSliceSubalgebra b hh.1
    let : Finite (rootReflectionGroup (R.cartanSliceSubalgebra b)) := hS.finite_rootReflectionGroup
    let := Fintype.ofFinite (rootReflectionGroup (R.cartanSliceSubalgebra b))
    obtain ⟨C⟩ := hS.nonempty_weightBasis
    obtain ⟨x,hx₀⟩ := C.exists_isRealRegular
    obtain ⟨B⟩ := hS.nonempty_sortedWeightBasis hx₀
    obtain ⟨w,hz⟩ := exists_zero_rate_of_weylMatching (k := l) (d := d) h₀ hh ν (by
      intro β Q w
      obtain ⟨μ,he',hχ⟩ := orbit_form hh ν w
      rw [← he']
      exact hr b hh μ (hχ.trans (hτ.1 lam)) Q) hx.2 hm (hx.1 b hh ν (hτ.1 lam) hx₀ B C)
      (fun Q => ih _ (Nat.lt_of_succ_le (Q.finrank_inverseCayleyCartan_splitPart hh).le)
        (Q.isThetaStableCartan_inverseCayleyCartan hh)) k.property.2 (heq.symm ▸ hg) (heq.symm ▸ hn)
    obtain ⟨μ,he',hχ⟩ := orbit_form hh ν w
    exact hn (hv b hh ⟨μ, hχ.trans (hτ.1 lam), by rw [he']; exact hz⟩ g hg hf)

/-- For at most one singular pair it suffices to test the compact Cartan
and Cartans reached by a single singular Cayley transform. -/
theorem eq_zero_of_one_pair_of_weylMatching
    (hp : HasRealCorootValuesOnePair (R.complexCartanForm lam))
    (hx : R.HasPolynomialCartanExpansions θ χ₀) (hm : R.HasWeylWallMatching θ)
    (hθ : ∀ a g, R.IsRegular g → θ (a * g * a⁻¹) = θ g)
    (hc : R.VanishesOnRegularCartan t θ)
    (hw : ∀ (b : LieSubalgebra ℝ R.lieAlgebra) (hb : R.IsThetaStableCartan b)
      {α : b →ₗ[ℝ] ℂ}, R.IsRealCartanRoot b α → ∀ (P : R.RealCartanRootTriple b α)
      (hf : R.IsCompactCartan (P.inverseCayleyCartan hb.1)) (μ : P.inverseCayleyCartan hb.1 →ₗ[ℝ] ℂ),
      R.cartanSliceParameterCharacter hf.1 (R.cartanSliceForm _ μ) = χ₀ →
      μ (P.inverseCayleyNormal hb.1) = 0 → R.VanishesOnRegularCartan b θ)
    (g : G) (hg : R.IsRegular g) : θ g = 0 := by
  obtain ⟨_,_,_,hs,hu⟩ := R.exists_finset_regularCartanPart R.isInnerType_of_connectedSpace
    (R.zeroGroup_eq_top_of_isCompactCartan ht)
  obtain ⟨b,hb,x,⟨hf,hr⟩,_⟩ := hu g hg
  rw [← hθ x g hg]
  have hI := R.isInnerType_of_connectedSpace
  refine vanishesOnRegularCartan_of_zero_rate_tests ht hΔ ?_ hx hm ?_ (hs b hb) _ hr hf
  · intro a ha μ hχ α P
    exact P.sliceCoroot_im_zero (R.hasRealCorootValuesOnePair_of_character hI ht hΔ hp ha μ hχ)
  intro a ha hz
  by_cases hat : R.IsCompactCartan a
  · obtain ⟨k,hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan hat ht
    exact hc.of_conj hθ hk
  obtain ⟨α,hα⟩ := R.exists_realCartanRoot_of_not_compact ht ha hat
  obtain ⟨P⟩ := R.nonempty_realCartanRootTriple ha hα
  obtain ⟨μ,hχ,hzero⟩ := hz
  have hp' := R.hasRealCorootValuesOnePair_of_character hI ht hΔ hp ha μ hχ
  have hF := P.compact_inverse_of_zero_rate ht ha hp' hzero
  exact hw a ha hα P hF (P.inverseCayleyForm ha.1 μ)
    ((P.inverseCayleyForm_character ha.1 μ).trans hχ) (inverse_normal_zero ha P μ hp' hzero)

end Langlands.RealReductive.RealReductiveGroup
