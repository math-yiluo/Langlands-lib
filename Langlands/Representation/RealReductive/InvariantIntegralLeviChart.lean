import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.CartanFullLeviRoots
import Langlands.Representation.RealReductive.CartanLevi
import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.Representation.RealReductive.CartanRootCharacterExponential
import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraCharacterProof
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.CartanRootAction

/-!
# Levi charts of a θ-stable Cartan subgroup

Let `𝔥` be a θ-stable Cartan subalgebra and `P` a parabolic pair whose split component is
`𝔞 = 𝔥 ∩ 𝔭`, with Levi group `L = Z_G(A)` and compact Cartan subalgebra `𝔱 = 𝔥` of `L`
(`P.leviCartan 𝔥`). This module writes the Cartan subgroup `H` of `⁰G` and its exponential
charts in the coordinates of the Levi reduction (Wallach 1988, 7.4.10, printed pp. 249–250):

* `exists_leviZeroToSlice_mul_splitZeroExp`: every `h ∈ H` is `h = t · exp Y` with `t` in the
  Cartan subgroup of `⁰L` for `𝔱` and `Y ∈ 𝔞 ∩ ⁰𝔤`;
* `cartanCompactProj`, `cartanSplitProj`: the decomposition `Y' = Y'_𝔨 + Y'_𝔭` of
  `Y' ∈ 𝔥 ∩ ⁰𝔤` into its parts in `𝔨` and `𝔭`, the first an element of `𝔱 ∩ ⁰𝔩`, the second of
  `𝔞 ∩ ⁰𝔤`;
* `leviZeroToSlice_mul_splitZeroExp_mul_cartanZeroExp`: `(t exp Y) exp Y' =
  (t exp Y'_𝔨) exp (Y + Y'_𝔭)`.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

open private coe_cartanZeroExp_eq_exp from
  Langlands.Representation.RealReductive.CartanRootCharacterExponential

variable (R : RealReductiveGroup 𝔸 G)

/-- A vector of the Lie algebra whose one-parameter subgroup lies in `⁰G` is in the Lie algebra
of `⁰G`. -/
theorem mem_zeroGroupLieAlgebra_of_mem_lieZeroGroup {X : R.lieAlgebra}
    (hX : X ∈ R.lieZeroGroup) : (X : 𝔸) ∈ R.zeroGroupLieAlgebra := by
  rw [← R.range_zeroLieAlgebraInclusion] at hX
  obtain ⟨Y, hY⟩ := hX
  have h : (Y : 𝔸) = (X : 𝔸) := congrArg Subtype.val hY
  exact h ▸ Y.2

/-- An element of the Lie algebra of `⁰G` lies in the Lie algebra of `G`, with its
one-parameter subgroup in `⁰G`. -/
theorem exists_mem_lieZeroGroup_of_mem_zeroGroupLieAlgebra {X : 𝔸}
    (hX : X ∈ R.zeroGroupLieAlgebra) :
    ∃ X' : R.lieAlgebra, X' ∈ R.lieZeroGroup ∧ (X' : 𝔸) = X :=
  ⟨R.zeroLieAlgebraInclusion ⟨X, hX⟩, R.zeroLieAlgebraInclusion_mem_lieZeroGroup _, rfl⟩

/-- The exponential of the compact factor `exp Y` on `𝔥 ∩ ⁰𝔤` is the exponential of `G`. -/
theorem coe_cartanZeroExp_apply (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (Y : R.cartanZeroLieAlgebra 𝔥) :
    (R.cartanZeroExp 𝔥 Y : G) = R.exp (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra) :=
  coe_cartanZeroExp_eq_exp R Y

theorem coe_cartanZeroToCartan_apply (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    (((R.cartanZeroToCartan 𝔥 Y : 𝔥) : R.lieAlgebra) : 𝔸) = (Y : 𝔸) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (R.cartanInclusion 𝔥) (R.cartanInclusion_injective 𝔥)).apply_symm_apply
      ⟨(Y : 𝔸), (Submodule.mem_inf.mp Y.2).1⟩)

/-- Exponentials of commuting vectors commute. -/
theorem commute_exp {X Y : R.lieAlgebra} (h : Commute (X : 𝔸) (Y : 𝔸)) :
    Commute (R.exp X) (R.exp Y) := by
  change R.exp X * R.exp Y = R.exp Y * R.exp X
  rw [← R.exp_add_of_commute h, ← R.exp_add_of_commute h.symm, add_comm]

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "L" => P.leviGroup
local notation "B" => P.leviCartan 𝔥

/-- The exponential of the Levi group is the exponential of `G`. -/
theorem coe_leviGroup_exp (Z : P.leviGroup.lieAlgebra) :
    ((P.leviGroup.exp Z : P.leviSubgroup) : G) = R.exp (P.leviLieInclusion Z) := by
  apply R.toUnits_injective
  apply Units.ext
  rw [R.coe_toUnits_exp]
  change ((P.leviGroup.toUnits (P.leviGroup.exp Z) : 𝔸ˣ) : 𝔸) = _
  rw [P.leviGroup.coe_toUnits_exp]
  rfl

theorem splitZeroExp_add (Y Z : P.splitZeroPart) :
    P.splitZeroExp (Y + Z) = P.splitZeroExp Y * P.splitZeroExp Z :=
  Subtype.ext (Subtype.ext (by
    change ((P.splitPartExp ((Y : P.splitPart) + (Z : P.splitPart)) : G)) = _
    rw [P.splitPartExp_add]
    rfl))

variable (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

/-- The Cartan involution `X ↦ X†` on `𝔥`. -/
def cartanDagger : 𝔥 →ₗ[ℝ] 𝔥 :=
  R.daggerLie.restrict (p := 𝔥.toSubmodule) (q := 𝔥.toSubmodule)
    (R.daggerLie_mem_of_isThetaStableCartan h𝔥)

/-- The `𝔨`-part `½ (X − X†)` of `X ∈ 𝔥`. -/
def cartanCompactPart' : 𝔥 →ₗ[ℝ] 𝔥 := (2⁻¹ : ℝ) • (LinearMap.id - cartanDagger h𝔥)

/-- The `𝔭`-part `½ (X + X†)` of `X ∈ 𝔥`. -/
def cartanSplitPart' : 𝔥 →ₗ[ℝ] 𝔥 := (2⁻¹ : ℝ) • (LinearMap.id + cartanDagger h𝔥)

theorem coe_cartanCompactPart' (X : 𝔥) :
    (((cartanCompactPart' h𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) =
      (2⁻¹ : ℝ) • ((X : 𝔸) - R.dagger (X : 𝔸)) :=
  rfl

theorem coe_cartanSplitPart' (X : 𝔥) :
    (((cartanSplitPart' h𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) =
      (2⁻¹ : ℝ) • ((X : 𝔸) + R.dagger (X : 𝔸)) :=
  rfl

theorem cartanCompactPart'_add_cartanSplitPart' (X : 𝔥) :
    cartanCompactPart' h𝔥 X + cartanSplitPart' h𝔥 X = X := by
  apply Subtype.ext; apply Subtype.ext
  change (((cartanCompactPart' h𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) +
    (((cartanSplitPart' h𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) = _
  rw [coe_cartanCompactPart', coe_cartanSplitPart', ← smul_add]
  rw [show (X : 𝔸) - R.dagger (X : 𝔸) + ((X : 𝔸) + R.dagger (X : 𝔸)) = (2 : ℝ) • (X : 𝔸) by
    rw [two_smul]; abel]
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem cartanCompactPart'_mem_realKAlgebra (X : 𝔥) :
    ((cartanCompactPart' h𝔥 X : 𝔥) : R.lieAlgebra) ∈ R.realKAlgebra := by
  rw [R.mem_realKAlgebra, coe_cartanCompactPart', map_smul, map_sub, R.dagger.apply_apply,
    ← smul_neg, neg_sub]

theorem cartanSplitPart'_mem_pSpace (X : 𝔥) :
    ((cartanSplitPart' h𝔥 X : 𝔥) : R.lieAlgebra) ∈ R.pSpace := by
  rw [R.mem_pSpace, coe_cartanSplitPart', map_smul, map_add, R.dagger.apply_apply, add_comm]

include hSplit in
theorem cartanSplitPart'_mem_splitPart (X : 𝔥) :
    (((cartanSplitPart' h𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
  rw [hSplit]
  exact Submodule.mem_map_of_mem
    (show ((cartanSplitPart' h𝔥 X : 𝔥) : R.lieAlgebra) ∈ 𝔥.toSubmodule ⊓ R.pSpace from
      ⟨(cartanSplitPart' h𝔥 X).2, cartanSplitPart'_mem_pSpace h𝔥 X⟩)

theorem cartanZeroToCartan_mem_lieZeroGroup (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanZeroToCartan 𝔥 Y : 𝔥) : R.lieAlgebra) ∈ R.lieZeroGroup := by
  obtain ⟨X', hX', he⟩ :=
    R.exists_mem_lieZeroGroup_of_mem_zeroGroupLieAlgebra (Submodule.mem_inf.mp Y.2).2
  have h : X' = ((R.cartanZeroToCartan 𝔥 Y : 𝔥) : R.lieAlgebra) :=
    Subtype.ext (he.trans (R.coe_cartanZeroToCartan_apply 𝔥 Y).symm)
  exact h ▸ hX'

theorem cartanSplitPart'_mem_lieZeroGroup (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((cartanSplitPart' h𝔥 (R.cartanZeroToCartan 𝔥 Y) : 𝔥) : R.lieAlgebra) ∈ R.lieZeroGroup := by
  set X := R.cartanZeroToCartan 𝔥 Y
  have h : ((cartanCompactPart' h𝔥 X : 𝔥) : R.lieAlgebra) +
      ((cartanSplitPart' h𝔥 X : 𝔥) : R.lieAlgebra) = (X : R.lieAlgebra) :=
    congrArg Subtype.val (cartanCompactPart'_add_cartanSplitPart' h𝔥 X)
  rw [eq_sub_of_add_eq' h]
  exact R.lieZeroGroup.sub_mem (cartanZeroToCartan_mem_lieZeroGroup Y)
    (R.realKAlgebra_le_lieZeroGroup (cartanCompactPart'_mem_realKAlgebra h𝔥 X))

/-- **The split part** `Y' ↦ Y'_𝔭 = ½ (Y' + Y'†)` from `𝔥 ∩ ⁰𝔤` to `𝔞 ∩ ⁰𝔤`. -/
def cartanSplitProj : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] P.splitZeroPart :=
  LinearMap.codRestrict P.splitZeroPart
    (LinearMap.codRestrict P.splitPart
      (R.cartanInclusion 𝔥 ∘ₗ cartanSplitPart' h𝔥 ∘ₗ R.cartanZeroToCartan 𝔥)
      (fun _ => P.cartanSplitPart'_mem_splitPart h𝔥 hSplit _))
    (fun Y => cartanSplitPart'_mem_lieZeroGroup h𝔥 Y)

include hSplit in
theorem cartanCompactPart'_mem_leviZero (X : 𝔥) :
    (((cartanCompactPart' h𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) ∈
      P.leviGroup.cartanZeroLieAlgebra (P.leviCartan 𝔥) := by
  refine Submodule.mem_inf.mpr ⟨⟨P.toLeviCartan h𝔥 hSplit (cartanCompactPart' h𝔥 X), rfl⟩, ?_⟩
  let K : P.leviGroup.lieAlgebra :=
    ⟨_, P.cartan_mem_leviGroup_lieAlgebra h𝔥 hSplit (cartanCompactPart' h𝔥 X)⟩
  have hK : K ∈ P.leviGroup.realKAlgebra :=
    (P.leviGroup.mem_realKAlgebra).mpr (cartanCompactPart'_mem_realKAlgebra h𝔥 X)
  exact P.leviGroup.mem_zeroGroupLieAlgebra_of_mem_lieZeroGroup
    (P.leviGroup.realKAlgebra_le_lieZeroGroup hK)

/-- **The compact part** `Y' ↦ Y'_𝔨 = ½ (Y' − Y'†)` from `𝔥 ∩ ⁰𝔤` to `𝔱 ∩ ⁰𝔩`, the
intersection of the Levi Cartan subalgebra with the Lie algebra of `⁰L`. -/
def cartanCompactProj :
    R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] P.leviGroup.cartanZeroLieAlgebra (P.leviCartan 𝔥) :=
  LinearMap.codRestrict (P.leviGroup.cartanZeroLieAlgebra (P.leviCartan 𝔥))
    (R.cartanInclusion 𝔥 ∘ₗ cartanCompactPart' h𝔥 ∘ₗ R.cartanZeroToCartan 𝔥)
    (fun _ => P.cartanCompactPart'_mem_leviZero h𝔥 hSplit _)

theorem coe_cartanCompactProj_add_cartanSplitProj (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((P.cartanCompactProj h𝔥 hSplit Y : 𝔸)) +
        (((P.cartanSplitProj h𝔥 hSplit Y : P.splitPart) : 𝔸)) = (Y : 𝔸) := by
  have h := congrArg (fun Z : 𝔥 => ((Z : R.lieAlgebra) : 𝔸))
    (cartanCompactPart'_add_cartanSplitPart' h𝔥 (R.cartanZeroToCartan 𝔥 Y))
  exact h.trans (R.coe_cartanZeroToCartan_apply 𝔥 Y)

/-- **The exponential in Levi coordinates**: `exp Y' = exp Y'_𝔨 · exp Y'_𝔭` in `G`. -/
theorem coe_cartanZeroExp_eq_mul (Y : R.cartanZeroLieAlgebra 𝔥) :
    ((R.cartanZeroExp 𝔥 Y : R.zeroGroup) : G) =
      (((P.leviGroup.cartanZeroExp (P.leviCartan 𝔥) (P.cartanCompactProj h𝔥 hSplit Y) :
          P.leviGroup.zeroGroup) : P.leviSubgroup) : G) *
        ((P.splitZeroExp (P.cartanSplitProj h𝔥 hSplit Y) : R.zeroGroup) : G) := by
  rw [R.coe_cartanZeroExp_apply, P.leviGroup.coe_cartanZeroExp_apply, P.coe_leviGroup_exp,
    P.coe_splitZeroExp, ← R.exp_add_of_commute]
  · congr 1
    apply Subtype.ext
    change _ = (((P.leviGroup.cartanZeroToCartan (P.leviCartan 𝔥)
      (P.cartanCompactProj h𝔥 hSplit Y) : P.leviCartan 𝔥) : P.leviGroup.lieAlgebra) : 𝔸) + _
    rw [P.leviGroup.coe_cartanZeroToCartan_apply, R.coe_cartanZeroToCartan_apply,
      coe_cartanCompactProj_add_cartanSplitProj]
  · apply R.commute_of_mem_thetaStableCartan h𝔥
    · exact (P.leviGroup.cartanZeroToCartan (P.leviCartan 𝔥) (P.cartanCompactProj h𝔥 hSplit Y)).2
    · exact (cartanSplitPart' h𝔥 (R.cartanZeroToCartan 𝔥 Y)).2

include h𝔥 hSplit in
/-- **Levi coordinates on the Cartan subgroup**: every `h ∈ H` is `t · exp Y` with `t` in the
Cartan subgroup of the Levi Cartan in `⁰L = M` and `Y ∈ 𝔞 ∩ ⁰𝔤`. -/
theorem exists_leviZeroToSlice_mul_splitZeroExp (hR : R.IsConnectedRealPoints)
    (h : R.cartanSubgroup 𝔥) :
    ∃ (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) (Y : P.splitZeroPart),
      ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
        R.zeroGroup) = h := by
  obtain ⟨-, -, V, hV, e, he⟩ := (cartanSubgroupStatement 𝔸 G R hR).2.1 𝔥 h𝔥
  obtain ⟨⟨t₀, X⟩, rfl⟩ := e.surjective h
  obtain ⟨e', he'⟩ := P.exists_zeroLeviCartanGroup_equiv zeroLeviLieAlgebraStatement h𝔥 hSplit
  let t := (P.leviCartanGroupEquiv h𝔥 hSplit zeroLeviLieAlgebraStatement).symm (e'.symm t₀)
  have hX : (X : R.lieAlgebra) ∈ 𝔥 ∧ (X : R.lieAlgebra) ∈ R.pSpace ∧
      ∀ s : ℝ, R.exp (s • (X : R.lieAlgebra)) ∈ R.zeroGroup := by
    have := X.2
    rw [← SetLike.mem_coe, hV] at this
    exact this
  have hXa : ((X : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
    rw [hSplit]
    exact Submodule.mem_map_of_mem (show (X : R.lieAlgebra) ∈ 𝔥.toSubmodule ⊓ R.pSpace from
      ⟨hX.1, hX.2.1⟩)
  let Ya : P.splitPart := ⟨_, hXa⟩
  have hYa : Ya ∈ P.splitZeroPart := P.mem_splitZeroPart.mpr fun s => by
    convert hX.2.2 s using 2
  refine ⟨t, ⟨Ya, hYa⟩, ?_⟩
  apply Subtype.ext
  rw [he]
  change ((t : P.leviGroup.zeroGroup) : P.leviSubgroup) * (P.splitZeroExp ⟨Ya, hYa⟩ : G) = _
  rw [P.coe_splitZeroExp]
  congr 1
  have h1 := he' (e'.symm t₀)
  rw [e'.apply_symm_apply] at h1
  exact h1

include hSplit in
/-- A vector of `𝔞` lies in `𝔥 ∩ 𝔭`. -/
theorem mem_cartan_of_mem_splitPart {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ P.splitPart) :
    X ∈ 𝔥 ∧ X ∈ R.pSpace := by
  rw [hSplit] at hX
  obtain ⟨X', hX', he⟩ := Submodule.mem_map.mp hX
  have h : X' = X := Subtype.ext he
  exact h ▸ hX'

include hSplit in
theorem splitZeroPart_mem_cartanZeroLieAlgebra (Y : P.splitZeroPart) :
    ((Y : P.splitPart) : 𝔸) ∈ R.cartanZeroLieAlgebra 𝔥 := by
  have h := P.mem_cartan_of_mem_splitPart hSplit
    (X := ⟨((Y : P.splitPart) : 𝔸), P.splitPart_le (Y : P.splitPart).2⟩) (Y : P.splitPart).2
  exact Submodule.mem_inf.mpr ⟨⟨⟨_, h.1⟩, rfl⟩, R.mem_zeroGroupLieAlgebra_of_mem_lieZeroGroup Y.2⟩

/-- **The inclusion** `𝔞 ∩ ⁰𝔤 ⊆ 𝔥 ∩ ⁰𝔤`. -/
def splitToCartanZero : P.splitZeroPart →ₗ[ℝ] R.cartanZeroLieAlgebra 𝔥 :=
  LinearMap.codRestrict (R.cartanZeroLieAlgebra 𝔥)
    (P.splitPart.subtype ∘ₗ P.splitZeroPart.subtype)
    (fun Y => P.splitZeroPart_mem_cartanZeroLieAlgebra hSplit Y)

theorem coe_splitToCartanZero (Y : P.splitZeroPart) :
    ((P.splitToCartanZero hSplit Y : R.cartanZeroLieAlgebra 𝔥) : 𝔸) = ((Y : P.splitPart) : 𝔸) :=
  rfl

theorem coe_cartanZeroExp_splitToCartanZero (Y : P.splitZeroPart) :
    ((R.cartanZeroExp 𝔥 (P.splitToCartanZero hSplit Y) : R.zeroGroup) : G) =
      ((P.splitZeroExp Y : R.zeroGroup) : G) := by
  rw [R.coe_cartanZeroExp_apply, P.coe_splitZeroExp]
  congr 1
  exact Subtype.ext (R.coe_cartanZeroToCartan_apply 𝔥 _)

include h𝔥 hSplit in
/-- Imaginary roots vanish on `𝔞`. -/
theorem imaginaryRoot_apply_splitToCartanZero {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (Y : P.splitZeroPart) :
    α (R.cartanZeroToCartan 𝔥 (P.splitToCartanZero hSplit Y)) = 0 := by
  set X := R.cartanZeroToCartan 𝔥 (P.splitToCartanZero hSplit Y)
  have hX : ((X : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
    rw [R.coe_cartanZeroToCartan_apply, coe_splitToCartanZero]
    exact (Y : P.splitPart).2
  apply Complex.ext
  · exact hα.2 X
  · exact RealReductiveGroup.cartanRoot_im_eq_zero_of_mem_pSpace h𝔥 hα.1 X
      (P.mem_cartan_of_mem_splitPart hSplit hX).2

include h𝔥 hSplit in
/-- Imaginary root characters are trivial on `exp 𝔞`. -/
theorem cartanRootCharacter_splitToCartanZero (hR : R.IsConnectedRealPoints)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot 𝔥 α) (Y : P.splitZeroPart) :
    R.cartanRootCharacter 𝔥 α
      (R.cartanZeroExpToSubgroup hR h𝔥.1 (P.splitToCartanZero hSplit Y)) = 1 := by
  apply Units.ext
  rw [RealReductiveGroup.cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔥 hα.1
    (R.cartanZeroToCartan 𝔥 (P.splitToCartanZero hSplit Y)) _ (R.coe_cartanZeroExp_apply 𝔥 _),
    P.imaginaryRoot_apply_splitToCartanZero h𝔥 hSplit hα, Complex.exp_zero, Units.val_one]

include h𝔥 hSplit in
/-- **Imaginary root characters in Levi coordinates**: for `h = t · exp Y` with `t` in the
Levi Cartan subgroup and `Y ∈ 𝔞 ∩ ⁰𝔤`, `ξ_α(h)` is the root character of the Levi root
`α|_𝔱` at `t`. -/
theorem leviCartanRootCharacter_eq (hR : R.IsConnectedRealPoints) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α) (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))
    (Y : P.splitZeroPart) (h : R.cartanSubgroup 𝔥)
    (he : ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
      R.zeroGroup) = h) :
    P.leviGroup.cartanRootCharacter (P.leviCartan 𝔥) (α.comp P.leviCartanInclusion) t =
      R.cartanRootCharacter 𝔥 α h := by
  let s := R.cartanZeroExpToSubgroup hR h𝔥.1 (P.splitToCartanZero hSplit Y)
  have hh : ((h : R.zeroGroup) : G) =
      (((t : P.leviGroup.zeroGroup) : P.leviSubgroup) : G) *
        ((P.splitZeroExp Y : R.zeroGroup) : G) := by
    rw [← he]; rfl
  have hs : ((s : R.zeroGroup) : G) = ((P.splitZeroExp Y : R.zeroGroup) : G) :=
    P.coe_cartanZeroExp_splitToCartanZero hSplit Y
  have ha : (((t : P.leviGroup.zeroGroup) : P.leviSubgroup) : G) =
      (((h * s⁻¹ : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hh, hs, mul_inv_cancel_right]
  rw [P.fullLeviCartanRootCharacter_eq h𝔥 hSplit zeroLeviLieAlgebraStatement hα t (h * s⁻¹) ha,
    map_mul, map_inv, P.cartanRootCharacter_splitToCartanZero h𝔥 hSplit hR hα, inv_one, mul_one]

include h𝔥 hSplit in
/-- **The chart identity**: `(t · exp Y) · exp Y' = (t · exp Y'_𝔨) · exp (Y + Y'_𝔭)`. -/
theorem leviChart_mul_cartanZeroExp (t : P.leviGroup.zeroGroup) (Y : P.splitZeroPart)
    (Y' : R.cartanZeroLieAlgebra 𝔥) :
    ((P.leviZeroToSlice t * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup) *
        R.cartanZeroExp 𝔥 Y' =
      ((P.leviZeroToSlice (t * P.leviGroup.cartanZeroExp (P.leviCartan 𝔥)
          (P.cartanCompactProj h𝔥 hSplit Y')) *
        P.splitZeroExp (Y + P.cartanSplitProj h𝔥 hSplit Y') : P.leviSlice) : R.zeroGroup) := by
  apply Subtype.ext
  set k : G := (((P.leviGroup.cartanZeroExp (P.leviCartan 𝔥) (P.cartanCompactProj h𝔥 hSplit Y') :
    P.leviGroup.zeroGroup) : P.leviSubgroup) : G)
  set a : G := ((P.splitZeroExp Y : R.zeroGroup) : G)
  set b : G := ((P.splitZeroExp (P.cartanSplitProj h𝔥 hSplit Y') : R.zeroGroup) : G)
  have hk := P.coe_cartanZeroExp_eq_mul h𝔥 hSplit Y'
  have hab : ((P.splitZeroExp (Y + P.cartanSplitProj h𝔥 hSplit Y') : R.zeroGroup) : G) = a * b := by
    rw [P.splitZeroExp_add]; rfl
  have hc : Commute a k := by
    simp only [a, k]
    rw [P.leviGroup.coe_cartanZeroExp_apply, P.coe_leviGroup_exp, P.coe_splitZeroExp]
    apply R.commute_exp
    apply R.commute_of_mem_thetaStableCartan h𝔥
    · exact (P.mem_cartan_of_mem_splitPart hSplit (Y : P.splitPart).2).1
    · exact (P.leviGroup.cartanZeroToCartan (P.leviCartan 𝔥) (P.cartanCompactProj h𝔥 hSplit Y')).2
  change (((P.leviZeroToSlice t : R.zeroGroup) : G) * a) * ((R.cartanZeroExp 𝔥 Y' : R.zeroGroup) : G) =
    (((P.leviZeroToSlice t : R.zeroGroup) : G) * k) *
      ((P.splitZeroExp (Y + P.cartanSplitProj h𝔥 hSplit Y') : R.zeroGroup) : G)
  rw [hk, hab, ← mul_assoc, mul_assoc _ a k, hc.eq]
  simp only [mul_assoc]
  rfl

section RegularSets

open Langlands.Algebra.LieCentralRadical (baseChangeHom baseChangeHom_tmul)
open private leviComplexInclusion leviComplexInclusion_mem_cartanRootSpace_iff
  zeroLeviFullLieInclusion leviComplexInclusion_comp_zeroLeviFullLieInclusion from
  Langlands.Representation.RealReductive.CartanFullLeviRoots

include h𝔥 hSplit in
/-- An imaginary root whose restriction to the Levi Cartan is a noncompact root of the Levi
group is noncompact: its root space lies in the complexified Levi algebra. -/
theorem isNoncompactImaginaryCartanRoot_of_levi {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot 𝔥 α)
    (hβ : P.leviGroup.IsNoncompactImaginaryCartanRoot (P.leviCartan 𝔥)
      (α.comp P.leviCartanInclusion)) :
    R.IsNoncompactImaginaryCartanRoot 𝔥 α := by
  refine ⟨hα, fun V hV => ?_⟩
  obtain ⟨W, hW⟩ :=
    P.exists_zeroLeviComplexInclusion_eq zeroLeviLieAlgebraStatement h𝔥 hSplit hα hV
  let U := baseChangeHom (K := ℂ) (zeroLeviFullLieInclusion P) W
  have hU : leviComplexInclusion P U = V :=
    (leviComplexInclusion_comp_zeroLeviFullLieInclusion P zeroLeviLieAlgebraStatement W).trans hW
  have hUr : U ∈ P.leviGroup.cartanRootSpace (P.leviCartan 𝔥) (α.comp P.leviCartanInclusion) :=
    (leviComplexInclusion_mem_cartanRootSpace_iff P h𝔥 hSplit α U).mp (hU.symm ▸ hV)
  have hm := Submodule.apply_mem_span_image_of_mem_span
    (leviComplexInclusion P).toLinearMap (hβ.2 hUr)
  rw [← hU]
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
  refine ⟨⟨P.leviLieInclusion X, ?_⟩, ?_⟩
  · rw [R.mem_pSpace]
    exact (P.leviGroup.mem_pSpace).mp X.2
  · change _ = leviComplexInclusion P ((1 : ℂ) ⊗ₜ[ℝ] (X : P.leviGroup.lieAlgebra))
    rw [leviComplexInclusion, baseChangeHom_tmul]

include h𝔥 hSplit in
/-- **Regular points in Levi coordinates**: if `x` is regular and its Cartan coordinate is
`t · exp Y`, then every lift `(t, w)` to the ρ-cover of the Levi group is regular. -/
theorem mem_leviRhoCoverRegularSet (hR : R.IsConnectedRealPoints) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    {x : R.rhoCover 𝔥 Φ} (hx : x ∈ R.rhoCoverRegularSet 𝔥 Φ)
    {t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)} {Y : P.splitZeroPart}
    (he : ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
      R.zeroGroup) = (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup))
    {w : ℂˣ} (hw : (t, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)) :
    (⟨(t, w), hw⟩ : P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)) ∈
      P.leviGroup.rhoCoverRegularSet (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) := by
  classical
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hαΦ, hαi⟩ := Finset.mem_filter.mp hα
  change ((P.leviGroup.cartanRootCharacter (P.leviCartan 𝔥) (α.comp P.leviCartanInclusion) t :
    ℂˣ) : ℂ) ≠ 1
  rw [P.leviCartanRootCharacter_eq h𝔥 hSplit hR hαi t Y _ he]
  exact hx α hαΦ

include h𝔥 hSplit in
/-- **Noncompact regular points in Levi coordinates**: if no noncompact imaginary root
character is `1` at `x`, the same holds for the Levi group at every lift `(t, w)`. -/
theorem mem_leviRhoCoverNoncompactRegularSet (hR : R.IsConnectedRealPoints)
    {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    {x : R.rhoCover 𝔥 Φ} (hx : x ∈ R.rhoCoverNoncompactRegularSet 𝔥 Φ)
    {t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)} {Y : P.splitZeroPart}
    (he : ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
      R.zeroGroup) = (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup))
    {w : ℂˣ} (hw : (t, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)) :
    (⟨(t, w), hw⟩ : P.leviGroup.rhoCover (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ)) ∈
      P.leviGroup.rhoCoverNoncompactRegularSet (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) := by
  classical
  intro β hβ hβn
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hαΦ, hαi⟩ := Finset.mem_filter.mp hα
  change ((P.leviGroup.cartanRootCharacter (P.leviCartan 𝔥) (α.comp P.leviCartanInclusion) t :
    ℂˣ) : ℂ) ≠ 1
  rw [P.leviCartanRootCharacter_eq h𝔥 hSplit hR hαi t Y _ he]
  exact hx α hαΦ (P.isNoncompactImaginaryCartanRoot_of_levi h𝔥 hSplit hαi hβn)

end RegularSets

end ParabolicPair

end Langlands.RealReductive

end
