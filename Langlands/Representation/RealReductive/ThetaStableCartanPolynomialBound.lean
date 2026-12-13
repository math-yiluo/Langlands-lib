import Langlands.Representation.Archimedean.HarishChandraRegularFixedCartan
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.CartanFrameCompact
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.CartanLengthConjugation
import Langlands.Representation.RealReductive.InductionRepresentation

/-! # Polynomial bounds from a finite family of θ-stable Cartans -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

open private conjSubalgebra_mul from Langlands.Representation.RealReductive.CartanFrameCompact

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

section Fixed

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

set_option maxHeartbeats 600000 in
/-- The fixed algebra of a regular element is Cartan in inner type. -/
theorem isCartanSubalgebra_fixedSubalgebra_of_innerType_via_tangent (hR : R.IsInnerType)
    {g : G} (hg : R.IsRegular g) : R.IsCartanSubalgebra (R.fixedSubalgebra g) := by
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let H := realAdjointFixedSubalgebra I g
  let : H.IsCartanSubalgebra :=
    (realAdjointFixedSubalgebra_cartan_of_isHarishChandraRegular I (R.isHarishChandraClass hR)
      Measure.haar (R.isHarishChandraRegular_of_isRegular hR hg)).2.1
  have he : H.map R.expChartLieEquiv.symm.toLieHom = R.fixedSubalgebra g := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      change groupTangentConjugation I g Y - Y = 0 at hY
      exact (R.groupTangentConjugation_eq_adjoint g Y).symm.trans (sub_eq_zero.mp hY)
    · intro hX
      refine ⟨R.expChartLieEquiv X, ?_, rfl⟩
      change groupTangentConjugation I g X - R.expChartLieEquiv X = 0
      exact sub_eq_zero.mpr ((R.groupTangentConjugation_eq_adjoint g X).trans hX)
  rw [← he]
  exact LieSubalgebra.isCartanSubalgebra_map R.expChartLieEquiv.symm H

end Fixed

/-- Regular elements of the ambient group centralizing a given Lie subalgebra pointwise. -/
def regularCartanPart (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : Set G :=
  {g | (∀ Y ∈ 𝔱, R.adjoint g Y = Y) ∧ R.IsRegular g}

/-- Finitely many θ-stable Cartans meet every regular conjugacy class, with a uniform
comparison of the lengths of the chosen representatives to the original lengths. -/
theorem exists_finset_regularCartanPart (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) :
    ∃ (s : Finset (LieSubalgebra ℝ R.lieAlgebra)) (L : ℝ), 0 < L ∧
      (∀ 𝔱 ∈ s, R.IsThetaStableCartan 𝔱) ∧
      ∀ g : G, R.IsRegular g → ∃ 𝔱 ∈ s, ∃ x : G,
        x * g * x⁻¹ ∈ R.regularCartanPart 𝔱 ∧
        1 + R.cartanLength (x * g * x⁻¹) ≤ L * (1 + R.cartanLength g) := by
  classical
  obtain ⟨s, hs, hcover⟩ := R.exists_finset_cartanSubalgebra_conj hR
  choose k hk using fun i : s => R.exists_thetaStableCartan_conj hR (hs i i.property)
  let t (i : s) := R.conjSubalgebra (k i : G) i
  obtain ⟨L, hL, hbound⟩ := R.exists_cartanLength_le_mul_cartanLength_conj
  refine ⟨Finset.univ.image t, L, hL, ?_, ?_⟩
  · intro 𝔱 h𝔱
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h𝔱
    exact hk i
  intro g hg
  obtain ⟨𝔱, h𝔱, y, hy⟩ := hcover _ (R.isCartanSubalgebra_fixedSubalgebra_of_innerType_via_tangent hR hg)
  let i : s := ⟨𝔱, h𝔱⟩
  let x : G := k i * (y : G)
  have he : R.conjSubalgebra x (R.fixedSubalgebra g) = t i := by
    dsimp only [x]
    rw [conjSubalgebra_mul R, hy]
  have hfix : ∀ Y ∈ t i, R.adjoint (x * g * x⁻¹) Y = Y := by
    rw [← he]
    rintro _ ⟨Z, hZ, rfl⟩
    change R.adjoint (x * g * x⁻¹) (R.adjoint x Z) = R.adjoint x Z
    rw [R.adjoint_conjugate_apply, R.mem_fixedSubalgebra.mp hZ]
  refine ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i), x,
    ⟨hfix, (R.isRegular_conjugate_iff x g).mpr hg⟩, ?_⟩
  let a : R.zeroGroup := ⟨x * g * x⁻¹, h₀.symm ▸ Subgroup.mem_top _⟩
  let b : R.cartanSubgroup (t i) := ⟨a, hfix⟩
  have hb := hbound (t i) (hk i) b x
  change 1 + R.cartanLength (x * g * x⁻¹) ≤ L * (1 + R.cartanLength (x⁻¹ * (x * g * x⁻¹) * x)) at hb
  rwa [show x⁻¹ * (x * g * x⁻¹) * x = g by group] at hb

/-- Polynomial growth of a class function on each θ-stable Cartan implies a uniform
polynomial bound on the regular set of a group of inner type with full zero group. -/
theorem exists_polynomialBound_of_thetaStableCartan (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (F : G → ℝ) (hconj : ∀ x g, R.IsRegular g → F (x * g * x⁻¹) = F g)
    (hlocal : ∀ 𝔱, R.IsThetaStableCartan 𝔱 → ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧
      ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) → R.IsRegular g →
        F g ≤ C * (1 + R.cartanLength g) ^ d) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ g : G, R.IsRegular g →
      F g ≤ C * (1 + R.cartanLength g) ^ d := by
  obtain ⟨s, L, hL, hs, hcov⟩ := R.exists_finset_regularCartanPart hR h₀
  choose c d hc hd hf using fun i : s => hlocal i (hs i i.property)
  let C := ∑ i, c i
  let D := ∑ i, d i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hc i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hd i
  refine ⟨C * L ^ D, D, mul_nonneg hC (Real.rpow_nonneg hL.le _), hD, ?_⟩
  intro g hg
  obtain ⟨𝔱, h𝔱, x, ⟨hfix, hreg⟩, hle⟩ := hcov g hg
  let i : s := ⟨𝔱, h𝔱⟩
  have hci : c i ≤ C := Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i)
  have hdi : d i ≤ D := Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)
  let a := x * g * x⁻¹
  have ha : 1 ≤ 1 + R.cartanLength a := le_add_of_nonneg_right (R.cartanLength_nonneg a)
  calc
    F g = F a := (hconj x g hg).symm
    _ ≤ c i * (1 + R.cartanLength a) ^ d i := hf i a hfix hreg
    _ ≤ C * (1 + R.cartanLength a) ^ D := mul_le_mul hci (Real.rpow_le_rpow_of_exponent_le ha hdi)
      (Real.rpow_nonneg (zero_le_one.trans ha) _) hC
    _ ≤ C * (L * (1 + R.cartanLength g)) ^ D := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans ha) hle hD) hC
    _ = _ := by
      rw [Real.mul_rpow hL.le (add_nonneg zero_le_one (R.cartanLength_nonneg g)), mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
