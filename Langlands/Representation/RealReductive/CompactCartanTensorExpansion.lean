import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanSliceRoots
import Langlands.Representation.RealReductive.CompactCartanTensorParameters
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof

/-! # The discrete-series tensor character on a translated compact Cartan slice -/

noncomputable section

open Filter Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
local notation "W" => R.compactWeylGroup 𝔱

/-- A representative of the compact Weyl group preserves the compact Cartan subalgebra. -/
theorem conjSubalgebra_eq_of_compactCartanWeylNormalizer (h𝔱 : R.IsCompactCartan 𝔱) (n : N) :
    R.conjSubalgebra (n : G) 𝔱 = 𝔱 :=
  conjSubalgebra_eq_of_mapsTo ((compactCartanCharacterData R 𝔱 h𝔱).2.1 n n.property)

/-- The Weyl action on a form is transport of the form by Cartan conjugation. -/
theorem weylAct_eq_cartanConjForms {n : G} (hn : ∀ X ∈ 𝔱, R.adjoint n⁻¹ X ∈ 𝔱)
    (h : R.conjSubalgebra n 𝔱 = 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    R.weylAct 𝔱 n hn lam = R.cartanConjForms h lam := by
  ext X
  rw [R.weylAct_apply, R.cartanConjForms_apply]
  exact congrArg lam (Subtype.ext (R.coe_cartanConjLieEquiv_symm h X).symm)

namespace CompactCartanSliceBasis

/-- The product of negative root factors on the slice is nonzero at a regular point. -/
theorem prod_negativeFactors_ne_zero {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀)
    (h𝔱 : R.IsCompactCartan 𝔱) (b : R.compactCartanSubgroup 𝔱) (hb : R.IsRegular (b : G)) :
    (∏ i : B.basis.NegativeLetterIndex, (1 - B.adjointEigenvalue h𝔱 b i)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun hi => ?_
  exact (ne_of_lt i.2) (B.realWeight_zero_of_adjointEigenvalue_one h𝔱 b hb i hi.symm)

end CompactCartanSliceBasis

namespace FiniteDimensionalCartanTraceData

variable {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {mu : 𝔱 →ₗ[ℝ] ℂ}
  (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ (-mu))

local notation "ι" => Fin (Module.finrank ℂ F.Space)
local notation "q" => (Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2

/-- The numerator coefficient for a Weyl representative and a trace weight on the slice at
`b`, including the discrete-series sign. -/
def tensorCartanCoefficient (b : R.compactCartanSubgroup 𝔱) (n : N)
    (ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ) (d : ℂ) (i : ι) : ℂ :=
  (-1 : ℂ) ^ q * d * (ξ b : ℂ) * D.coefficient ((n : G)⁻¹ * (b : G) * (n : G)) i

/-- On a translated Cartan slice, the tensor character is a finite sum of geometric exponentials
with parameters given by Weyl translates of the shifted trace weights. -/
theorem character_mul_trace_cartanExpansion [Fintype W] (h𝔱 : R.IsCompactCartan 𝔱)
    {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀) (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (b : R.compactCartanSubgroup 𝔱) (hb : R.IsRegular (b : G))
    (n : W → N) (hn : ∀ w, R.conjSubalgebra (n w : G) 𝔱 = 𝔱)
    (Θ : R.zeroGroup → ℂ) (ξ : W → (R.compactCartanSubgroup 𝔱 →* ℂˣ)) (d : W → ℂ)
    (ζ : (𝔱 →ₗ[ℝ] ℂ) → (R.compactCartanSubgroup 𝔱 →* ℂˣ))
    (hξ : ∀ w, R.IsCharacterDifferential 𝔱 (ξ w) (R.cartanConjForms (hn w) (lam + mu) - rho Δ))
    (hζ : ∀ α ∈ Δ, ∀ (c : R.compactCartanSubgroup 𝔱), ∀ Y ∈ R.rootSpace 𝔱 (-α),
      R.complexAdjoint (c : G) Y = (ζ α c : ℂ) • Y)
    (hΘ : ∀ (g : R.zeroGroup) (hg : (g : G) ∈ R.compactCartanSubgroup 𝔱), R.IsRegular (g : G) →
      Θ g * ∏ᶠ α ∈ Δ, (1 - (ζ α ⟨g, hg⟩ : ℂ)) =
        (-1 : ℂ) ^ q * ∑ᶠ w : W, d w * (ξ w ⟨g, hg⟩ : ℂ)) :
    ∀ᶠ y in 𝓝 (0 : 𝔱),
      let g := b * ⟨R.cartanSlice 𝔱 y, R.cartanSlice_mem_compactCartanSubgroup 𝔱 h𝔱.1 y⟩
      Θ ⟨g, R.connectedComponentOfOne_le_zeroGroup_of_isCompactCartan h𝔱
        (R.compactCartanSubgroup_le_connectedComponentOfOne 𝔱 g.property)⟩ *
        Matrix.trace (F.finiteDimensionalMatrix (g : G)) =
      ∑ j : W × ι, geometricExponential
        ((R.cartanSliceForm 𝔱 (R.cartanConjForms (hn j.1) (D.tensorParameter lam j.2) - rho Δ)).comp
          (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
        (cartanSliceRootForm B.basis (R.cartanSliceEquiv 𝔱).toLinearEquiv)
        (fun i => B.adjointEigenvalue h𝔱 b i)
        (D.tensorCartanCoefficient b (n j.1) (ξ j.1) (d j.1) j.2) y := by
  let s (y : 𝔱) : R.compactCartanSubgroup 𝔱 :=
    ⟨R.cartanSlice 𝔱 y, R.cartanSlice_mem_compactCartanSubgroup 𝔱 h𝔱.1 y⟩
  have hreg : ∀ᶠ y in 𝓝 (0 : 𝔱), R.IsRegular ((b * s y : R.compactCartanSubgroup 𝔱) : G) := by
    have hc : Continuous (fun y : 𝔱 => (b : G) * R.cartanSlice 𝔱 y) :=
      continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
    have hmem : (b : G) * R.cartanSlice 𝔱 0 ∈ R.regularSet := by
      change R.IsRegular ((b : G) * R.cartanSlice 𝔱 0)
      simpa only [R.cartanSlice_zero, mul_one] using hb
    exact hc.continuousAt.eventually (R.isOpen_regularSet.mem_nhds hmem)
  filter_upwards [hreg] with y hy
  dsimp only
  let c := b * s y
  let g : R.zeroGroup := ⟨c, R.connectedComponentOfOne_le_zeroGroup_of_isCompactCartan h𝔱
    (R.compactCartanSubgroup_le_connectedComponentOfOne 𝔱 c.property)⟩
  let p := ∏ i : B.basis.NegativeLetterIndex, (1 - B.adjointEigenvalue h𝔱 c i)
  have hp : p = ∏ᶠ α ∈ Δ, (1 - (ζ α c : ℂ)) := by
    rw [hΔX₀]
    exact B.prod_negativeFactors_eq h𝔱 c (fun α => (ζ α c : ℂ))
      (fun α hα => hζ α (hΔX₀ ▸ hα) c)
  have hchar := hΘ g c.property hy
  change Θ g * (∏ᶠ α ∈ Δ, (1 - (ζ α c : ℂ))) =
    (-1 : ℂ) ^ q * ∑ᶠ w : W, d w * (ξ w c : ℂ) at hchar
  rw [← hp, finsum_eq_sum_of_fintype] at hchar
  replace hchar := (eq_div_iff (B.prod_negativeFactors_ne_zero h𝔱 c hy)).2 hchar
  change Θ g * Matrix.trace (F.finiteDimensionalMatrix (c : G)) = _
  rw [hchar, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hξy : (ξ w c : ℂ) = (ξ w b : ℂ) *
      Complex.exp ((R.cartanConjForms (hn w) (lam + mu) - rho Δ) y) := by
    rw [show c = b * s y from rfl, map_mul, Units.val_mul, hξ w y (s y) rfl]
  have htrace := D.trace_mul_exp_conj (hn w) (b : G) y
  change Matrix.trace (F.finiteDimensionalMatrix (c : G)) = _ at htrace
  rw [hξy, htrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [geometricExponential, tensorCartanCoefficient, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, R.cartanSliceForm_apply_equiv,
    B.cartanSliceRootForm_eq, LinearMap.liftBaseChange_tmul, one_smul,
    ← B.adjointEigenvalue_mul_slice, Finset.prod_inv_distrib]
  have he : (R.cartanConjForms (hn w) (D.tensorParameter lam i) - rho Δ) y =
      (R.cartanConjForms (hn w) (lam + mu) - rho Δ) y + R.cartanConjForms (hn w) (D.weight i) y := by
    simp only [tensorParameter, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  rw [he, Complex.exp_add]
  change _ = _ * p⁻¹
  ring

end FiniteDimensionalCartanTraceData

end Langlands.RealReductive.RealReductiveGroup
