import Langlands.Representation.RealReductive.CartanCompactExpansion
import Langlands.Representation.RealReductive.RealCartanWallNumeratorMatching
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup


attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
open Filter _root_.Topology
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
local notation "ι" => R.splitCartanInclusion 𝔱

variable {R} {α : 𝔱 →ₗ[ℝ] ℂ}
namespace RealCartanRootTriple
variable (P : R.RealCartanRootTriple 𝔱 α) (ht : R.IsThetaStableCartan 𝔱)
local notation "V" => rankOneRootKernel α
local notation "D" => P.inverseCayleyCartan (And.left ht)
local notation "H'" => R.cartanSliceSubalgebra D
local notation "W'" => rootReflectionGroup H'
local notation "w'" => P.inverseCayleyWeyl (And.left ht)
local notation "j" => P.inverseCayleyTangent (And.left ht)
local notation "N" => P.inverseCayleyNormal (And.left ht)
local notation "ν₀" => R.cartanSliceForm 𝔱
local notation "ν₁" => (fun x => R.cartanSliceForm D (P.inverseCayleyForm (And.left ht) x))

/-- The induction hypothesis on the adjacent Cartan with both parameters
transported by the same Cayley map. -/
def HasInverseCayleySigns (θ : G → ℂ) (lam mu : 𝔱 →ₗ[ℝ] ℂ) : Prop :=
  ∃ (_ : Fintype W') (X : H') (B : SortedWeightBasis H' X) (C : WeightBasis H'),
    R.HasCartanRateSigns B C θ (ν₁ lam) (ν₁ mu)

variable {θ : G → ℂ} {ν μ : 𝔱 →ₗ[ℝ] ℂ}

set_option maxHeartbeats 1300000 in
private theorem compact_reindex [Fintype W] [Fintype W'] (ha : R.IsRealCartanRoot 𝔱 α)
    (hr : IsRealCorootRegular (ν₀ ν)) (c : W' → ℂ) (p : V × ℝ) :
    schmidCartanWallExpansion (fun v : W' => R.cartanSliceRestrictForm D (v.val (ν₁ ν))) c
      (j p.1 + p.2 • N) = P.wallNumerator (ν₀ ν) (fun w => c (w' w)) (2 * Complex.I) p := by
  unfold schmidCartanWallExpansion wallNumerator
  rw [← Equiv.sum_comp (w').toEquiv]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (fun z => c (w' w) * Complex.exp z) (P.inverseCayleyWeyl_compact_apply ht.1 ha hr w p.1 p.2)

include ht in
private theorem split_reindex [Fintype W] (ha : R.IsRealCartanRoot 𝔱 α)
    (hr : IsRealCorootRegular (ν₀ ν)) (c : W → ℂ) (p : V × ℝ) :
    schmidCartanWallExpansion (fun w : W => R.cartanSliceRestrictForm 𝔱 (w.val (ν₀ ν))) c
      (p.1.val + p.2 • P.coroot) = P.wallNumerator (ν₀ ν) c 2 p := by
  unfold schmidCartanWallExpansion wallNumerator
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (fun z => c w * Complex.exp z) (P.sliceWall_split_apply ha
    (hr.weyl (R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht.1) w) p.1 p.2)

variable {k l b : R.cartanSubgroup 𝔱} {K : 𝔱} {d Z : ↥(𝔱.toSubmodule ⊓ R.pSpace)}
  {t : Finset (𝔱 →ₗ[ℝ] ℂ)}

set_option maxHeartbeats 1500000 in
private theorem transport_sign [Fintype W'] (h₀ : R.zeroGroup = ⊤)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) (hb : R.IsFixedWallBasis k d t)
    (hf : R.IsFixedCartanFacet t α Z) (hl : R.IsGenericCartanShift k l K)
    {l' : R.cartanSubgroup D} (he : (l' : G) = (l : G)) (c : W' → ℂ)
    (hs : ∀ v, c v ≠ 0 → ∀ X, (∀ β ∈ R.fixedPositiveRoots l' (P.inverseCayleySplitVector ht Z hf.zero),
      0 ≤ R.cartanSplitRoot D β X) → R.sliceSplitRate (v.val (ν₁ μ)) X ≤ 0)
    (w : W) (hw : c (w' w) ≠ 0) (Y : ↥S) (hy : ∀ γ ∈ t, 0 ≤ R.cartanSplitRoot 𝔱 γ Y)
    (hz : R.cartanSplitRoot 𝔱 α Y = 0) : R.sliceSplitRate (w.val (ν₀ μ)) Y ≤ 0 := by
  have hm : (l' : G) = (l : G) * R.cartanSlice D 0 := by rw [R.cartanSlice_zero, mul_one, he]
  rw [← P.inverseCayleyWeyl_splitRate ht μ w Y hz]
  apply hs _ hw
  intro β hβ
  exact P.inverseCayleySplitVector_nonneg ht h₀ hg hb hf hl.mem hl.roots
    (show ((0 : D) : R.lieAlgebra) ∈ R.realKAlgebra from R.realKAlgebra.zero_mem) hm hy hz hβ.1 hβ.2

variable [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X₀ : R.cartanSliceSubalgebra 𝔱} {B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀}
  {C : WeightBasis (R.cartanSliceSubalgebra 𝔱)}

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
theorem matching_at_facet [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) (hb : R.IsFixedWallBasis k d t)
    (hf : R.IsFixedCartanFacet t α Z) (hl : R.IsGenericCartanShift k l K)
    (he : (b : G) = (l : G) * R.exp Z.val) (hw : IsRankOneCartanWall α b)
    (hθ : R.HasRegularCasimirRepresentative θ) (hr : IsRealCorootRegular (ν₀ ν))
    (hi : P.HasInverseCayleySigns ht θ ν μ) (a : W → ℂ)
    (hs : ∀ᶠ p in 𝓝 (0 : V × ℝ), 0 < p.2 →
      R.cartanSliceDenominator B C b (p.1.val + p.2 • P.coroot) *
        θ ((b : G) * R.cartanSlice 𝔱 (p.1.val + p.2 • P.coroot)) =
      schmidCartanWallExpansion (fun w : W => R.cartanSliceRestrictForm 𝔱 (w.val (ν₀ ν))) a
        (p.1.val + p.2 • P.coroot)) :
    ∃ (a' : W → ℂ) (u : ℂ), (∀ᶠ z in 𝓝 (0 : V),
      R.sliceWallDerivative P (ν₀ ν) a z = u * R.sliceWallDerivative P (ν₀ ν) a' z) ∧
      ∀ w, a' w ≠ 0 → ∀ Y : ↥S, (∀ γ ∈ t, 0 ≤ R.cartanSplitRoot 𝔱 γ Y) →
        R.cartanSplitRoot 𝔱 α Y = 0 → R.sliceSplitRate (w.val (ν₀ μ)) Y ≤ 0 := by
  obtain ⟨ft, X, B', C', hsign⟩ := hi
  have hα := (hb.positive α hf.mem).1
  have hal : R.IsFixedRealRoot l α := ⟨hα.1, Units.ext ((hl.roots α hα.1.1).mpr hα)⟩
  have hab : R.IsFixedRealRoot b α := ⟨hα.1, Units.ext ((hw α hα.1.1).mpr (Or.inl rfl))⟩
  let l' : R.cartanSubgroup D := ⟨l, P.mem_cartanSubgroup_inverseCayley ht hal⟩
  let b' : R.cartanSubgroup D := ⟨b, P.mem_cartanSubgroup_inverseCayley ht hab⟩
  have ht' := P.isThetaStableCartan_inverseCayleyCartan ht
  have he' : (b' : G) = (l' : G) * R.exp (P.inverseCayleySplitVector ht Z hf.zero).val := he
  have hn : (N : R.lieAlgebra) ∈ R.realKAlgebra :=
    R.mem_realKAlgebra.mpr (congrArg Subtype.val P.daggerLie_compactDirection)
  obtain ⟨c, hc, hcs⟩ := hsign.compact_expansion h₀ ht' (k := l') hl.mem he'
    (P.isCartanWallChart_compact ht hα.1 hw (b' := b') rfl) hn
  let y (p : V × ℝ) := j p.1 + p.2 • N
  have hs' := hs.mono fun p hp h => (hp h).trans (P.split_reindex ht hα.1 hr a p)
  have hc' := hc.mono fun p hp h => (hp h).trans (P.compact_reindex ht hα.1 hr c p)
  obtain ⟨u, -, hu⟩ := P.sliceWallDerivative_matching ht hα.1 hw h₀ ht' B C B' C' b' rfl y
    (fun p => rfl) hθ (ν₀ ν) a (fun w => c (w' w)) hs' hc'
  exact ⟨_, u, hu, P.transport_sign ht h₀ hg hb hf hl (l' := l') rfl c hcs⟩

set_option maxHeartbeats 1300000 in
omit [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem derivative_forward [Fintype W] (ρ ψ : H →ₗ[ℂ] ℂ) (c : W → ℂ) (u : ℂ)
    (x z : LinearMap.ker (Complex.reLm.comp α)) :
    R.sliceWallDerivative P ψ (R.cartanForwardCoefficients (fun w : W => w.val ψ) ρ x.val
      (fun w => u * c w)) z =
    u * R.sliceWallDerivative P ψ c (x + z) / Complex.exp (R.cartanSliceRestrictForm 𝔱 ρ x.val) := by
  simp only [sliceWallDerivative, schmidCartanNormalDerivative_eq_wallExpansion,
    schmidCartanWallExpansion, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cartanForwardCoefficients, map_add, Complex.exp_add]
  change ((R.sliceSplitRate (w.val ψ) P.splitNormal : ℂ) *
    (u * c w * Complex.exp (R.sliceWallWeight α (w.val ψ) x) /
      Complex.exp (R.cartanSliceRestrictForm 𝔱 ρ x.val))) * _ = _
  ring

set_option maxHeartbeats 1300000 in
omit [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem derivative_unshift [Fintype W] (ρ ψ : H →ₗ[ℂ] ℂ) (c a : W → ℂ) (u : ℂ)
    (x : LinearMap.ker (Complex.reLm.comp α)) (he : ∀ᶠ z in 𝓝 (0 : LinearMap.ker (Complex.reLm.comp α)), R.sliceWallDerivative P ψ
      (R.cartanForwardCoefficients (fun w : W => w.val ψ) ρ x.val c) z =
      u * R.sliceWallDerivative P ψ a z) :
    ∃ a' : W → ℂ, (∀ w, a' w ≠ 0 → a w ≠ 0) ∧
      ∃ U, IsOpen U ∧ Set.Nonempty U ∧ Set.EqOn (R.sliceWallDerivative P ψ c)
        (R.sliceWallDerivative P ψ a') U := by
  let r := Complex.exp (R.cartanSliceRestrictForm 𝔱 ρ x.val)
  let a' (w : W) := r * u * a w / Complex.exp (R.sliceWallWeight α (w.val ψ) x)
  have he' : R.cartanForwardCoefficients (fun w : W => w.val ψ) ρ x.val a' = fun w => u * a w := by
    funext w
    change (r * u * a w / Complex.exp (R.sliceWallWeight α (w.val ψ) x)) *
      Complex.exp (R.sliceWallWeight α (w.val ψ) x) / r = _
    rw [div_mul_cancel₀ _ (Complex.exp_ne_zero _), mul_assoc, mul_div_cancel_left₀ _
      (show r ≠ 0 from Complex.exp_ne_zero _)]
  refine ⟨a', fun w h e => h (by simp [a', e]), ?_⟩
  have htend : Tendsto (fun z : LinearMap.ker (Complex.reLm.comp α) => z - x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z : LinearMap.ker (Complex.reLm.comp α) => z - x) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto x
  have hev : ∀ᶠ z in 𝓝 x, R.sliceWallDerivative P ψ c z = R.sliceWallDerivative P ψ a' z := by
    filter_upwards [htend.eventually he] with z hz
    have hd := P.derivative_forward ρ ψ c 1 x (z-x)
    have hd' := P.derivative_forward ρ ψ a' 1 x (z-x)
    simp only [one_mul, add_sub_cancel, he'] at hd hd'
    have hmul : R.sliceWallDerivative P ψ (fun w => u * a w) (z-x) =
        u * R.sliceWallDerivative P ψ a (z-x) := by
      simp only [sliceWallDerivative, schmidCartanNormalDerivative_eq_wallExpansion,
        schmidCartanWallExpansion, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    exact (div_left_inj' (Complex.exp_ne_zero _)).mp (hd.symm.trans (hz.trans (hmul.symm.trans hd')))
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hev
  exact ⟨U, ho, ⟨x,hx⟩, fun _ h => hu h⟩

set_option maxHeartbeats 1800000 in
theorem facet_comparison [Fintype W] (h₀ : R.zeroGroup = ⊤)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) (hb : R.IsFixedWallBasis k d t)
    (ha : α ∈ t) (hl : R.IsGenericCartanShift k l K)
    (hθ : R.HasRegularCasimirRepresentative θ) (hr : IsRealCorootRegular (ν₀ ν))
    (hi : P.HasInverseCayleySigns ht θ ν μ)
    (hloc : R.HasRegularCartanNumerators B C θ (fun w : W => w.val (ν₀ ν))) (c : W → ℂ)
    (hc : ∀ Y ∈ R.fixedOpenChamber k d, R.HasBasedCartanExpansion B C k θ
      (fun w : W => w.val (ν₀ ν)) (K + ι Y) c) :
    ∃ a' : W → ℂ, (∃ U, IsOpen U ∧ Set.Nonempty U ∧ Set.EqOn (R.sliceWallDerivative P (ν₀ ν) c)
        (R.sliceWallDerivative P (ν₀ ν) a') U) ∧
      ∀ w, a' w ≠ 0 → ∀ Y : ↥S, (∀ γ ∈ t, 0 ≤ R.cartanSplitRoot 𝔱 γ Y) →
        R.cartanSplitRoot 𝔱 α Y = 0 → R.sliceSplitRate (w.val (ν₀ μ)) Y ≤ 0 := by
  obtain ⟨Z, hz, hp⟩ := hb.facet α ha
  have hf : R.IsFixedCartanFacet t α Z := ⟨ha,hz,hp⟩
  obtain ⟨b,he,hw⟩ := hf.exists_rankOneCartanWall hb h₀ ht hg hl.mem hl.roots
  have hs := P.split_expansion_at_facet h₀ ht hb hf hl he hw hloc hc
  obtain ⟨a,u,hu,hsign⟩ := P.matching_at_facet ht h₀ hg hb hf hl he hw hθ hr hi _ hs
  have hx : (α (K + ι Z)).re = 0 := by
    rw [map_add, Complex.add_re, cartanRoot_re_eq_zero_of_mem_realKAlgebra ht (hb.positive α ha).1.1.1 K hl.compact,
      zero_add]
    exact hz
  obtain ⟨a', ha', hu'⟩ := P.derivative_unshift (C.rho X₀) (ν₀ ν) c a u ⟨K + ι Z, hx⟩ hu
  exact ⟨a', hu', fun w hw => hsign w (ha' w hw)⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
