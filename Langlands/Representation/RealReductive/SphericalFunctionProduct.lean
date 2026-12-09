import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.RealReductive.IwasawaFactors
import Langlands.Representation.RealReductive.SphericalFunction

/-! # The Iwasawa weight and the product identity for the real spherical function -/

noncomputable section

open MeasureTheory NormedSpace
open scoped Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "K" => R.maximalCompact

namespace IwasawaCoordinates

private theorem homeomorph_apply_factors (X : d.split) (Y : 𝔫) (k : K) :
    d.homeomorph (X, Y, k) = R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) * (k : G) :=
  congrFun d.homeomorph_eq_iwasawaMap (X, Y, k)

theorem projection_factors (X : d.split) (Y : 𝔫) (k : K) :
    d.projection (R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) * (k : G)) = X := by
  rw [← d.homeomorph_apply_factors X Y k]
  exact congrArg Prod.fst (d.homeomorph.symm_apply_apply (X, Y, k))

theorem exists_iwasawa_factors (g : G) :
    ∃ (X : d.split) (Y : 𝔫) (k : K),
      g = R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) * (k : G) := by
  obtain ⟨⟨X, Y, k⟩, h⟩ := d.homeomorph.surjective g
  exact ⟨X, Y, k, h.symm.trans (d.homeomorph_apply_factors X Y k)⟩

theorem continuous_projection : Continuous d.projection :=
  continuous_fst.comp d.homeomorph.symm.continuous

theorem projection_coe_compact (k : K) : d.projection (k : G) = 0 := by
  simpa only [ZeroMemClass.coe_zero, R.exp_zero, one_mul] using d.projection_factors 0 0 k

theorem projection_mul_compact (g : G) (k : K) :
    d.projection (g * (k : G)) = d.projection g := by
  obtain ⟨X, Y, l, rfl⟩ := d.exists_iwasawa_factors g
  rw [mul_assoc (R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra))]
  exact (d.projection_factors X Y (l * k)).trans (d.projection_factors X Y l).symm

private theorem commute_split (X Z : d.split) :
    Commute ((X : R.lieAlgebra) : 𝔸) ((Z : R.lieAlgebra) : 𝔸) :=
  sub_eq_zero.mp (congrArg (fun W : d.split => ((W : R.lieAlgebra) : 𝔸))
    (d.isMaximalAbelian.prop.2.trivial X Z))

theorem projection_exp_split_mul (X : d.split) (g : G) :
    d.projection (R.exp (X : R.lieAlgebra) * g) = X + d.projection g := by
  obtain ⟨Z, Y, k, rfl⟩ := d.exists_iwasawa_factors g
  rw [← mul_assoc, ← mul_assoc, ← R.exp_add_of_commute (d.commute_split X Z),
    d.projection_factors Z Y k]
  exact d.projection_factors (X + Z) Y k

private theorem exp_split_mem_normalizer (X : d.split) :
    R.toUnits (R.exp (X : R.lieAlgebra)) ∈
      Subgroup.normalizer (R.iwasawaN d.direction : Set 𝔸ˣ) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [R.toUnits_exp]
  exact mem_normalizer_contractionSubgroup (R.iwasawaA_le_range d.isMaximalAbelian
    (R.expUnit_mem_iwasawaA d.isMaximalAbelian X))
    (Units.ext (d.commute_split d.direction X).exp_right.symm.exp_right.symm.eq)

private theorem exists_exp_nilpotent_of_toUnits_mem {g : G}
    (hg : R.toUnits g ∈ R.iwasawaN d.direction) :
    ∃ Y : 𝔫, R.exp (Y : R.lieAlgebra) = g := by
  obtain ⟨_, ⟨Y, hY, rfl⟩, h⟩ := (R.bijOn_expUnit_iwasawaN d.isMaximalAbelian
    d.direction).surjOn hg
  exact ⟨⟨Y, hY⟩, R.toUnits_injective ((R.toUnits_exp Y).trans h)⟩

theorem projection_exp_nilpotent_mul (Y : 𝔫) (g : G) :
    d.projection (R.exp (Y : R.lieAlgebra) * g) = d.projection g := by
  obtain ⟨X, Z, k, rfl⟩ := d.exists_iwasawa_factors g
  let a := R.exp (X : R.lieAlgebra)
  let n := R.exp (Y : R.lieAlgebra)
  let n' := R.exp (Z : R.lieAlgebra)
  have hn : R.toUnits n ∈ R.iwasawaN d.direction := by
    rw [show n = R.exp (Y : R.lieAlgebra) from rfl, R.toUnits_exp]
    exact R.expUnit_mem_iwasawaN d.isMaximalAbelian d.direction Y
  have hn' : R.toUnits n' ∈ R.iwasawaN d.direction := by
    rw [show n' = R.exp (Z : R.lieAlgebra) from rfl, R.toUnits_exp]
    exact R.expUnit_mem_iwasawaN d.isMaximalAbelian d.direction Z
  have hconj := (Subgroup.mem_normalizer_iff''.mp (d.exp_split_mem_normalizer X)
    (R.toUnits n)).mp hn
  have hmem : R.toUnits (a⁻¹ * n * a * n') ∈ R.iwasawaN d.direction := by
    rw [map_mul, map_mul, map_mul, map_inv]
    exact (R.iwasawaN d.direction).mul_mem hconj hn'
  obtain ⟨W, hW⟩ := d.exists_exp_nilpotent_of_toUnits_mem hmem
  have hprod : n * (a * n' * (k : G)) = a * R.exp (W : R.lieAlgebra) * (k : G) := by
    rw [hW]
    group
  change d.projection (n * (a * n' * (k : G))) = d.projection (a * n' * (k : G))
  rw [hprod, d.projection_factors, d.projection_factors]

/-- The weight of the logarithmic `A`-coordinate in the spherical integral. -/
def iwasawaWeight (g : G) : ℝ :=
  Real.exp (d.rho (d.projection g))

theorem continuous_iwasawaWeight : Continuous d.iwasawaWeight :=
  (d.rho.continuous_of_finiteDimensional.comp d.continuous_projection).rexp

theorem iwasawaWeight_coe_compact (k : K) : d.iwasawaWeight (k : G) = 1 := by
  rw [iwasawaWeight, d.projection_coe_compact, map_zero, Real.exp_zero]

theorem iwasawaWeight_mul_compact (g : G) (k : K) :
    d.iwasawaWeight (g * (k : G)) = d.iwasawaWeight g := by
  rw [iwasawaWeight, d.projection_mul_compact]
  rfl

theorem iwasawaWeight_exp_mul (X : d.split) (Y : 𝔫) (g : G) :
    d.iwasawaWeight (R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) * g) =
      Real.exp (d.rho X) * d.iwasawaWeight g := by
  simp only [iwasawaWeight, mul_assoc, d.projection_exp_split_mul,
    d.projection_exp_nilpotent_mul, map_add, Real.exp_add]

end IwasawaCoordinates

local notation "dk" => HarishChandraSchwartz.normalizedHaar K

theorem sphericalXi_eq_integral_iwasawaWeight (g : G) :
    sphericalXi d g = ∫ k : K, d.iwasawaWeight ((k : G) * g) ∂dk :=
  rfl

theorem continuous_sphericalXi : Continuous (sphericalXi d) := by
  have := R.secondCountableTopology
  have := R.locallyCompactSpace
  have hf : Continuous (fun p : G × K => d.iwasawaWeight ((p.2 : G) * p.1)) :=
    d.continuous_iwasawaWeight.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
  change Continuous (fun g : G => ∫ k : K, d.iwasawaWeight ((k : G) * g) ∂dk)
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous hf isCompact_univ)

@[simp] theorem sphericalXi_one : sphericalXi d 1 = 1 := by
  simp [sphericalXi_eq_integral_iwasawaWeight, d.iwasawaWeight_coe_compact]

theorem sphericalXi_mul_compact (g : G) (k : K) :
    sphericalXi d (g * (k : G)) = sphericalXi d g := by
  simp only [sphericalXi_eq_integral_iwasawaWeight, ← mul_assoc, d.iwasawaWeight_mul_compact]

theorem sphericalXi_compact_mul (k : K) (g : G) :
    sphericalXi d ((k : G) * g) = sphericalXi d g := by
  simpa only [sphericalXi_eq_integral_iwasawaWeight, Subgroup.coe_mul, mul_assoc] using
    (integral_mul_right_eq_self (μ := dk) (fun l : K => d.iwasawaWeight ((l : G) * g)) k)

/-- Averaging over the middle compact factor gives the product of the two spherical values. -/
theorem integral_sphericalXi_mul_compact_mul (x y : G) :
    ∫ k : K, sphericalXi d (x * (k : G) * y) ∂dk = sphericalXi d x * sphericalXi d y := by
  let F : K → K → ℝ := fun k l => d.iwasawaWeight ((l : G) * (x * (k : G) * y))
  have hF : Continuous (Function.uncurry F) :=
    d.continuous_iwasawaWeight.comp ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const))
  have hFi : Integrable (Function.uncurry F) (Measure.prod dk dk) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner (l : K) :
      ∫ k : K, F k l ∂dk = d.iwasawaWeight ((l : G) * x) * sphericalXi d y := by
    obtain ⟨X, Y, k', h⟩ := d.exists_iwasawa_factors ((l : G) * x)
    have hpt (k : K) :
        F k l = Real.exp (d.rho X) * d.iwasawaWeight (((k' * k : K) : G) * y) := by
      change d.iwasawaWeight ((l : G) * (x * (k : G) * y)) = _
      rw [← mul_assoc, ← mul_assoc (l : G), h]
      simpa only [Subgroup.coe_mul, mul_assoc] using
        (d.iwasawaWeight_exp_mul X Y (((k' * k : K) : G) * y))
    simp_rw [hpt]
    have hinv := integral_mul_left_eq_self (μ := dk)
      (fun k : K => d.iwasawaWeight ((k : G) * y)) k'
    rw [integral_const_mul, hinv, h]
    rw [sphericalXi_eq_integral_iwasawaWeight, IwasawaCoordinates.iwasawaWeight,
      d.projection_factors]
  calc
    ∫ k : K, sphericalXi d (x * (k : G) * y) ∂dk = ∫ k : K, ∫ l : K, F k l ∂dk ∂dk := rfl
    _ = ∫ l : K, ∫ k : K, F k l ∂dk ∂dk := integral_integral_swap hFi
    _ = ∫ l : K, d.iwasawaWeight ((l : G) * x) * sphericalXi d y ∂dk :=
      integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = sphericalXi d x * sphericalXi d y := integral_mul_const _ _

end Langlands.RealReductive.RealReductiveGroup
