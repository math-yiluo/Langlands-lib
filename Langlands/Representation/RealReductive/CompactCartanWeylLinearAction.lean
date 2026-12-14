import Langlands.Representation.RealReductive.CompactCartanWeylDifference

/-! # The compact Weyl quotient on the Cartan and its weights -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
local notation "W" => R.compactWeylGroup 𝔱

private def normalizerOnCartan : N →* Module.End ℝ 𝔱 where
  toFun n := (R.adjoint (n : G)).toLinearMap.restrict
    ((compactCartanCharacterData R 𝔱 h𝔱).2.1 _ n.property)
  map_one' := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    change R.adjoint (1 : G) X = (X : R.lieAlgebra)
    rw [map_one]
    rfl
  map_mul' n m := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    change R.adjoint ((n : G) * (m : G)) X = R.adjoint (n : G) (R.adjoint (m : G) X)
    rw [map_mul, LinearEquiv.mul_apply]

section Kernel
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem normalizerOnCartan_ker :
    (weylConjugation (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)).ker ≤
      (R.normalizerOnCartan h𝔱).ker := by
  rw [weylConjugation_ker]
  intro n hn
  refine MonoidHom.mem_ker.mpr (LinearMap.ext fun X => Subtype.ext ?_)
  change R.adjoint (n : G) X = (X : R.lieAlgebra)
  rw [R.adjoint_eq_self_iff_commute]
  apply Langlands.LinearLieGroup.commute_of_forall_commute_exp
  intro t
  have hb := (compactCartanCharacterData R 𝔱 h𝔱).1 (t • X)
  have he := Subgroup.mem_centralizer_iff.mp hn.2 _ hb
  have h := congrArg (fun g : G => (R.toUnits g : A)) he.symm
  simp only [map_mul, Units.val_mul, R.coe_toUnits_exp] at h
  exact h

end Kernel

/-- The adjoint action of the normalizer descended to the compact Weyl quotient. -/
def compactWeylOnCartan : W →* Module.End ℝ 𝔱 :=
  QuotientGroup.lift _ (R.normalizerOnCartan h𝔱) (R.normalizerOnCartan_ker h𝔱)

theorem compactWeylOnCartan_mk (n : N)
    (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule) :
    R.compactWeylOnCartan h𝔱 (QuotientGroup.mk n) =
      (R.adjoint (n : G)).toLinearMap.restrict hn := rfl

/-- The action on complex-valued real-linear forms is by inverse pullback. -/
def compactWeylOnWeights : W →* Module.End ℝ V where
  toFun s := {
    toFun μ := μ.comp (R.compactWeylOnCartan h𝔱 s⁻¹)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    refine LinearMap.ext fun μ => LinearMap.ext fun X => ?_
    change μ (R.compactWeylOnCartan h𝔱 (1 : W)⁻¹ X) = μ X
    rw [inv_one, map_one, Module.End.one_apply]
  map_mul' s u := by
    refine LinearMap.ext fun μ => LinearMap.ext fun X => ?_
    change μ (R.compactWeylOnCartan h𝔱 (s * u)⁻¹ X) =
      μ (R.compactWeylOnCartan h𝔱 u⁻¹ (R.compactWeylOnCartan h𝔱 s⁻¹ X))
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]

theorem compactWeylOnWeights_mk (n : N) (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱) :
    ⇑(R.compactWeylOnWeights h𝔱 (QuotientGroup.mk n)) = R.weylAct 𝔱 (n : G) hn := rfl

theorem compactWeylOnWeights_mk_apply (n : N) (μ : V) :
    R.compactWeylOnWeights h𝔱 (QuotientGroup.mk n) μ =
      R.cartanConjForms (R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 n) μ := by
  have hn := (compactCartanCharacterData R 𝔱 h𝔱).2.1 _ (n⁻¹).property
  exact R.weylAct_eq_cartanConjForms hn _ μ

variable [ConnectedSpace G]

private theorem int_sign_cast (s : W) :
    ((if (R.compactWeylOnCartan h𝔱 s).det = 1 then 1 else -1 : ℤ) : ℝ) =
      (R.compactWeylOnCartan h𝔱 s).det := by
  have : Finite W := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  have h : |(R.compactWeylOnCartan h𝔱 s).det| = 1 := by
    apply (abs_pow_eq_one _ (Nat.card_pos (α := W)).ne').mp
    rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one, abs_one]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h <;> norm_num [h]

/-- The determinant sign of the compact Weyl action, valued in the integers. -/
def compactWeylSign : W →* ℤ where
  toFun s := if (R.compactWeylOnCartan h𝔱 s).det = 1 then 1 else -1
  map_one' := by simp
  map_mul' s t := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, R.int_sign_cast, R.int_sign_cast, R.int_sign_cast, map_mul, map_mul]

theorem compactWeylSign_cast (s : W) :
    (R.compactWeylSign h𝔱 s : ℝ) = (R.compactWeylOnCartan h𝔱 s).det := R.int_sign_cast h𝔱 s

theorem compactWeylSign_mk (n : N)
    (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule) :
    (R.compactWeylSign h𝔱 (QuotientGroup.mk n) : ℝ) =
      LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) := R.compactWeylSign_cast h𝔱 _

end Langlands.RealReductive.RealReductiveGroup
