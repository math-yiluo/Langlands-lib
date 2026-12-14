import Langlands.Representation.RealReductive.CompactWallSymmetricDenominator
import Langlands.Representation.RealReductive.LimitCompactCartanLocalTrace

/-! # Local split expansion at a prescribed compact logarithm -/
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

set_option maxHeartbeats 1300000 in
private theorem compact_phase_eq {t : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan t)
    {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)} {ψ : R.zeroGroup → ℂ}
    (hf : R.IsCompactCartanCharacterFormula t lam Δ ψ) (j : R.compactWeylGroup t)
    (x y : t) (hx : R.exp (x : R.lieAlgebra) = R.exp (y : R.lieAlgebra)) :
    Complex.exp ((discreteSeriesWeylRate ht lam j - rho Δ) x) =
      Complex.exp ((discreteSeriesWeylRate ht lam j - rho Δ) y) := by
  obtain ⟨ξ,_,_,_,hd,_,_⟩ := hf
  let N := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup t)
  let n : N := j.out
  have hn := (compactCartanCharacterData R t ht).2.1 (n : G) n.property
  have hi : ∀ Z ∈ t, R.adjoint (n : G)⁻¹ Z ∈ t :=
    (compactCartanCharacterData R t ht).2.1 _ (n⁻¹ : N).property
  have he := (hd n hn hi).1
  rw [show (QuotientGroup.mk n : R.compactWeylGroup t) = j from Quotient.out_eq' j,
    R.weylAct_eq_cartanConjForms hi (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n)] at he
  let c : R.compactCartanSubgroup t :=
    ⟨R.cartanSlice t x, R.cartanSlice_mem_compactCartanSubgroup t ht.1 _⟩
  exact (he x c rfl).symm.trans (he y c hx)

private theorem scale_phase_diff (a b e c d : ℂ) :
    a / b * (c / e - d / e) = a / (e * b) * (c - d) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "K" => R.cartanSliceSubalgebra k
local notation "ν(" a ")" => R.cartanSliceForm h (P.splitWallParameter hh a)

variable {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}

set_option maxHeartbeats 1500000 in
theorem chamberWallCoefficient_log_eq {Δ : Set (k →ₗ[ℝ] ℂ)} {ψ : R.zeroGroup → ℂ}
    (hf : R.IsCompactCartanCharacterFormula k lam Δ ψ) (x y : k)
    (hx : R.exp (x : R.lieAlgebra) = R.exp (y : R.lieAlgebra)) :
    P.chamberWallCoefficient hh ht lam Δ x = P.chamberWallCoefficient hh ht lam Δ y := by
  funext w
  unfold chamberWallCoefficient
  by_cases hw : P.wallActionSign hh ht w = 0
  · rw [hw, mul_zero, zero_mul, zero_mul]
  unfold wallActionSign at hw
  obtain ⟨j,hj,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have he := IsWallWeylAction.rate P hh ht (Finset.mem_filter.mp hj).2 lam
  rw [he, compact_phase_eq ht hf j x y hx]

/-- The compact phase with determinant and parity in symmetric normalization. -/
def symmetricWallPhase (lam : k →ₗ[ℝ] ℂ) (x : k) (w : W) : ℂ :=
  (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
    P.wallActionSign hh ht w * Complex.exp (P.wallCayleyRate hh ν(lam) w x)

variable {X : (R.cartanSliceSubalgebra h)}
  (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X) (C : WeightBasis (R.cartanSliceSubalgebra h))

/-- The split coefficient for a given chamber at a prescribed compact logarithm. -/
def symmetricSplitWallCoefficient (b : R.cartanSubgroup h) (lam : k →ₗ[ℝ] ℂ)
    (S : Finset (k →ₗ[ℝ] ℂ)) (x : k) (w : W) : ℂ :=
  if P.wallNormalRate ν(2 • rho (S : Set _)) w < 0 then
    (Complex.I * rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0 /
      P.symmetricWallDerivative hh S x) *
    (P.symmetricWallPhase hh ht lam x w - P.symmetricWallPhase hh ht lam x (P.wallPartner hα w))
  else 0

include hb in
set_option maxHeartbeats 1900000 in
theorem splitWallCoefficient_eq_symmetric {Y : k} (D : R.CompactCartanSliceBasis k Y)
    (hS : R.positiveRootsOf k Y = (S : Set _)) (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    P.splitWallCoefficient hh hα (P.splitWallParameter hh (2 • rho (S : Set _))) B C D.basis
      D.toWeightBasis b (P.chamberWallCoefficient hh ht lam (S : Set _) x) =
      P.symmetricSplitWallCoefficient hh hα ht B C b lam S x := by
  have hc (w : W) : P.chamberWallCoefficient hh ht lam (S : Set _) x w =
      P.symmetricWallPhase hh ht lam x w / Complex.exp (rho (S : Set _) x) := by
    rw [chamberWallCoefficient, symmetricWallPhase, LinearMap.sub_apply, Complex.exp_sub, mul_div_assoc]
  funext w
  unfold splitWallCoefficient symmetricSplitWallCoefficient
  split
  · rw [hc, hc, ← P.compactWallDerivative_eq_symmetric hh hα hb ht D hS x hx]
    exact scale_phase_diff _ _ _ _ _
  · rfl

variable {δ : HilbertRepresentation.{v,w} G}

set_option maxHeartbeats 1500000 in
private theorem limit_compact_formula [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {a : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
    (hl : R.IsLimitOfDiscreteSeries t a Δ δ) (c : R.splitComponent →* ℂˣ) :
    ∃ ψ : R.zeroGroup → ℂ, R.IsCompactCartanCharacterFormula t a Δ ψ := by
  let := R.locallyCompactSpace_zeroGroup
  let := t2Space_group R
  obtain ⟨f,hf⟩ := hl.exists_compactCartanLocalTraceDensity (μ := Measure.haar) (χ := c)
    (hl.traceClass (χ := c) Measure.haar)
  exact ⟨f ∘ Subtype.val, hf.2⟩

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ : R.splitComponent →* ℂˣ} {Θ : G → ℂ}

include hb in
set_option maxHeartbeats 2400000 in
theorem symmetricLimitWall [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hlim : R.IsLimitOfDiscreteSeries k lam (S : Set _) δ)
    (hΘ : IsLocalRegularTraceDensity δ χ μ Θ) (hX : IsRealRegular H X)
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      R.HasBasedCartanExpansion B C b Θ (fun w : W => w.val.symm ν(lam)) (P.splitWallChart (z,t))
        (P.symmetricSplitWallCoefficient hh hα hlim.1 B C b lam S x) := by
  obtain ⟨y,Y,D,hy,hY,he⟩ := P.exists_limitWallChamber (Δ := (S : Set _)) (lam := lam)
    (b := b) (χ := χ) (μ := μ) hh hα hb hR hlim hΘ B hX C
  obtain ⟨ψ,hf⟩ := limit_compact_formula hlim χ
  rw [P.chamberWallCoefficient_log_eq (Δ := (S : Set _)) (lam := lam) (ψ := ψ)
      hh hlim.1 hf y x (hy.trans hx.symm),
    P.splitWallCoefficient_eq_symmetric (S := S) (lam := lam) (b := b)
      hh hα hb hlim.1 B C D hY x hx] at he
  exact he

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
