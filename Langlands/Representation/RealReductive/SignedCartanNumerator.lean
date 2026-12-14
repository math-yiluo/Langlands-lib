import Langlands.Representation.RealReductive.CartanFacetMatching
import Langlands.Representation.RealReductive.DiscreteSeriesChamberGrowth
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

variable [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {𝔟 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔟 →ₗ[ℝ] ℂ)} {θ : G → ℂ}
  {lam mu : 𝔟 →ₗ[ℝ] ℂ} {τ : (𝔟 →ₗ[ℝ] ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ)}
  {X₀ : R.cartanSliceSubalgebra 𝔱}
local notation "ν₀" => R.cartanSliceForm 𝔱

/-- Availability of expansions at the prescribed infinitesimal character on
all theta-stable Cartans for parameters with injective Weyl orbit map. -/
def HasRegularSeedExpansions (θ : G → ℂ) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (hh : R.IsThetaStableCartan 𝔥)
    (ν : R.cartanSliceSubalgebra 𝔥 →ₗ[ℂ] ℂ), R.cartanSliceParameterCharacter hh.1 ν = χ →
    Function.Injective (fun w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔥) => w.val ν) →
    ∀ {X : R.cartanSliceSubalgebra 𝔥}, IsRealRegular (R.cartanSliceSubalgebra 𝔥) X →
      ∀ (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔥) X) (C : WeightBasis (R.cartanSliceSubalgebra 𝔥))
        [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra 𝔥))],
      R.HasRegularCartanNumerators B C θ (fun w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔥) => w.val ν)

set_option maxHeartbeats 2400000 in
private theorem signs_of_adjacent (h₀ : R.zeroGroup = ⊤) (h𝔟 : R.IsCompactCartan 𝔟)
    (ht : R.IsThetaStableCartan 𝔱) (ν μ : 𝔱 →ₗ[ℝ] ℂ) (hr : IsRealCorootRegular (ν₀ ν))
    (hsign : ∀ w : W, ∀ β h, IsNormalizedCoroot β h → (w.val (ν₀ ν) h).re < 0 →
      (w.val (ν₀ μ) h).re ≤ 0)
    (hbound : R.HasPolynomialWeylBound θ) (hcas : R.HasRegularCasimirRepresentative θ)
    (B : SortedWeightBasis H X₀) (C : WeightBasis H) [Fintype W]
    (hloc : R.HasRegularCartanNumerators B C θ (fun w : W => w.val (ν₀ ν)))
    (hi : ∀ {α : 𝔱 →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple 𝔱 α), P.HasInverseCayleySigns ht θ ν μ) :
    R.HasCartanRateSigns B C θ (ν₀ ν) (ν₀ μ) := by
  refine ⟨hloc, fun k d hk hg => ?_⟩
  obtain ⟨c, hc⟩ := hloc.slice ht.1 k (ι d) hg
  obtain ⟨t, hb⟩ := exists_fixedWallBasis ht k d
  let P (i : t) := Classical.choice (R.nonempty_realCartanRootTriple ht (hb.positive _ i.property).1.1)
  have hch := hb.chamber ht (fun _ ha => ha.split_ne_zero h₀ ht hg) P
  let a := Complex.exp (R.cartanSliceRestrictForm 𝔱 (C.rho X₀) (ι d))
  let c' := R.cartanChamberCoefficient (ν₀ ν) c (ι d) a
  have hbase : R.HasBasedCartanExpansion B C k θ (fun w : W => w.val (ν₀ ν)) (ι d) c' :=
    HasCartanSliceNumerator.based (b := k) (x := ι d) (C := C) ht.1 hc
  obtain ⟨K, l, hl, hgen⟩ := hbase.exists_generic_shift h₀ ht hk hg hloc
  have hgrowth := (hb.hasChamberRayGrowth B C h₀ ht hk hg hbound (hloc.slice ht.1 k) hc).translate (ι d) a
  choose a' he hs using fun i : t => (P i).facet_comparison ht h₀ hg hb i.property hl hcas hr
    (hi (P i)) hloc c' hgen
  refine ⟨c, hc, fun w hw Y hy => ?_⟩
  have hw' : c' w ≠ 0 := div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hw) (Complex.exp_ne_zero _)
  exact hch.nonpos h𝔟 ht hr hsign c' a' hgrowth he
    (fun i v hv X hx => hs i v hv X (fun γ hγ => hx ⟨γ,hγ⟩)) w hw' Y
    (fun i => hy _ (hb.positive _ i.property))

set_option maxHeartbeats 2400000 in
/-- The nonpositive translated rates on the closed chamber, by induction
on the dimension of the split part of the Cartan. -/
theorem hasCartanRateSigns_of_seed (h₀ : R.zeroGroup = ⊤) (h𝔟 : R.IsCompactCartan 𝔟)
    (hΔ : R.IsPositiveSystem 𝔟 Δ) (hr : R.IsRegularParameter 𝔟 lam)
    (hd : R.IsDominant 𝔟 Δ lam) (hd' : R.IsDominant 𝔟 Δ mu)
    (hi : ∀ X, (lam X).re = 0) (hi' : ∀ X, (mu X).re = 0)
    (hbound : R.HasPolynomialWeylBound θ) (hcas : R.HasRegularCasimirRepresentative θ)
    (hloc : R.HasRegularSeedExpansions θ (R.compactCartanCentralCharacter h𝔟 hΔ lam))
    (ht : R.IsThetaStableCartan 𝔱)
    (hp : R.IsCompactCorootTransport fun par => R.complexCartanForm (τ par))
    (hχ : R.cartanSliceParameterCharacter ht.1 (ν₀ (τ lam)) = R.compactCartanCentralCharacter h𝔟 hΔ lam)
    (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (C : WeightBasis H) [fin : Fintype W] :
    R.HasCartanRateSigns B C θ (ν₀ (τ lam)) (ν₀ (τ mu)) := by
  revert fin
  induction 𝔱 using WellFounded.induction (measure (fun h : LieSubalgebra ℝ R.lieAlgebra =>
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace))).wf with
  | h t ih =>
    intro fin
    have hinj := hp.injective h𝔟 ht.1 hr hi
    have hl := hloc t ht _ hχ hinj hX B C
    refine R.signs_of_adjacent h₀ h𝔟 ht (τ lam) (τ mu) (hp.slice.regular h𝔟 hr hi)
      (fun w _ _ ha => hp.sign h𝔟 ht.1 hΔ hd hd' hi hi' w ha) hbound hcas B C hl ?_
    intro α P
    have ht' := P.isThetaStableCartan_inverseCayleyCartan ht
    have hS := R.isSplitCartan_cartanSliceSubalgebra _ ht'.1
    let : Finite (rootReflectionGroup (R.cartanSliceSubalgebra (P.inverseCayleyCartan ht.1))) :=
      hS.finite_rootReflectionGroup
    obtain ⟨C'⟩ := hS.nonempty_weightBasis
    obtain ⟨X', hX'⟩ := C'.exists_isRealRegular
    obtain ⟨B'⟩ := hS.nonempty_sortedWeightBasis hX'
    let ft := Fintype.ofFinite (rootReflectionGroup (R.cartanSliceSubalgebra (P.inverseCayleyCartan ht.1)))
    refine ⟨ft, X', B', C', ?_⟩
    exact ih (P.inverseCayleyCartan ht.1) (Nat.lt_of_succ_le (P.finrank_inverseCayleyCartan_splitPart ht).le)
      ht' (P.inverseCayleyForm_coroots ht.1 hp) ((P.inverseCayleyForm_character ht.1 (τ lam)).trans hχ)
      hX' B' C'

set_option maxHeartbeats 1500000 in
/-- A seed expansion indexed by inverse Weyl elements with nonpositive
translated rates at the given regular split displacement. -/
theorem exists_signed_cartanSliceNumerator (h₀ : R.zeroGroup = ⊤) (h𝔟 : R.IsCompactCartan 𝔟)
    (hΔ : R.IsPositiveSystem 𝔟 Δ) (hr : R.IsRegularParameter 𝔟 lam)
    (hd : R.IsDominant 𝔟 Δ lam) (hd' : R.IsDominant 𝔟 Δ mu)
    (hi : ∀ X, (lam X).re = 0) (hi' : ∀ X, (mu X).re = 0)
    (hbound : R.HasPolynomialWeylBound θ) (hcas : R.HasRegularCasimirRepresentative θ)
    (hloc : R.HasRegularSeedExpansions θ (R.compactCartanCentralCharacter h𝔟 hΔ lam))
    (ht : R.IsThetaStableCartan 𝔱)
    (hp : R.IsCompactCorootTransport fun par => R.complexCartanForm (τ par))
    (hχ : R.cartanSliceParameterCharacter ht.1 (ν₀ (τ lam)) = R.compactCartanCentralCharacter h𝔟 hΔ lam)
    (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (C : WeightBasis H) [Fintype W]
    {k : R.cartanSubgroup 𝔱} {d : ↥S} (hk : (k : G) ∈ R.maximalCompact)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) :
    ∃ c : W → ℂ, R.HasCartanSliceNumerator B (C.rho X₀) ((k : G) * R.exp d.val) θ
      (fun w : W => w.val.symm (ν₀ (τ lam))) c ∧
      ∀ w : W, c w ≠ 0 → R.sliceSplitRate (w.val.symm (ν₀ (τ mu))) d ≤ 0 := by
  have hs := R.hasCartanRateSigns_of_seed h₀ h𝔟 hΔ hr hd hd' hi hi' hbound hcas hloc ht hp hχ hX B C
  obtain ⟨c, hc, hsign⟩ := hs.signed k d hk hg
  refine ⟨fun w => c w⁻¹, ?_, fun w hw => hsign w⁻¹ hw d (fun _ h => h.2.le)⟩
  unfold HasCartanSliceNumerator at hc ⊢
  filter_upwards [hc] with x hx
  exact hx.trans (Equiv.sum_comp (Equiv.inv W) (fun w : W => c w *
    Complex.exp (R.cartanSliceRestrictForm 𝔱 (w.val (ν₀ (τ lam))) x))).symm

end Langlands.RealReductive.RealReductiveGroup
