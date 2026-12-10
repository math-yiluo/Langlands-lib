import Langlands.Algebra.ComplexifiedCartan
import Langlands.Algebra.ReductiveAdjointRank
import Langlands.Representation.RealReductive.CompactCentreDerivedParameters
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.LieAlgebraCentralRadical

/-! # The derived part of a θ-stable Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

open LieAlgebra LieModule
open scoped TensorProduct
open Langlands.Algebra Langlands.Algebra.LieCentralRadical

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "𝔡" => LieAlgebra.derivedSeries ℝ R.lieAlgebra 1
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

/-- The intersection of a real Cartan Lie subalgebra with the derived ideal, inside that ideal. -/
def derivedCartan (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : LieSubalgebra ℝ 𝔡 :=
  𝔥.comap (𝔡).incl

private theorem isKilling_centerQuotient_lieAlgebra :
    IsKilling ℝ (R.lieAlgebra ⧸ 𝔷) :=
  isKilling_centerQuotient R.hasCentralRadical_lieAlgebra.radical_eq_center

theorem isKilling_complexDerivedLieAlgebra : IsKilling ℂ (ℂ ⊗[ℝ] 𝔡) := by
  have : IsKilling ℝ 𝔡 :=
    isKilling_derived_of_radical_eq_center R.hasCentralRadical_lieAlgebra.radical_eq_center
  exact isKilling_baseChange

/-- Projection onto the derived summand of the real reductive Lie algebra. -/
def derivedLieProjection : R.lieAlgebra →ₗ⁅ℝ⁆ 𝔡 := by
  have := R.isKilling_centerQuotient_lieAlgebra
  exact derivedPart

@[simp]
theorem derivedLieProjection_coe (x : 𝔡) : R.derivedLieProjection (x : R.lieAlgebra) = x := by
  have := R.isKilling_centerQuotient_lieAlgebra
  exact derivedPart_coe x

theorem sub_derivedLieProjection_mem_center (x : R.lieAlgebra) :
    x - (R.derivedLieProjection x : R.lieAlgebra) ∈ 𝔷 := by
  have := R.isKilling_centerQuotient_lieAlgebra
  let e := centerProdDerivedEquiv (K := ℝ) (L := R.lieAlgebra)
  obtain ⟨⟨z, d⟩, hd⟩ := e.surjective x
  rw [← hd]
  change centerProdDerivedEquiv (z, d) -
    (derivedPart (K := ℝ) (centerProdDerivedEquiv (z, d)) : R.lieAlgebra) ∈ 𝔷
  rw [derivedPart_centerProdDerivedEquiv, centerProdDerivedEquiv_apply,
    add_sub_cancel_right]
  exact z.2

private theorem derivedLieProjection_eq_zero_of_mem_center {x : R.lieAlgebra} (hx : x ∈ 𝔷) :
    R.derivedLieProjection x = 0 := by
  have := R.isKilling_centerQuotient_lieAlgebra
  have h := derivedPart_centerProdDerivedEquiv (⟨x, hx⟩ : 𝔷) (0 : 𝔡)
  change derivedPart (K := ℝ) x = 0
  simpa only [centerProdDerivedEquiv_apply, LieSubmodule.coe_zero, add_zero] using h

private theorem derivedLieProjection_mem_cartan (h𝔥 : R.IsCartanSubalgebra 𝔥)
    {x : R.lieAlgebra} (hx : x ∈ 𝔥) : R.derivedLieProjection x ∈ R.derivedCartan 𝔥 := by
  change (R.derivedLieProjection x : R.lieAlgebra) ∈ 𝔥
  have hz := center_le_cartan h𝔥 (R.sub_derivedLieProjection_mem_center x)
  simpa only [sub_sub_cancel] using 𝔥.sub_mem hx hz

/-- The derived projection restricted to a Cartan Lie subalgebra. -/
def cartanDerivedProjection (h𝔥 : R.IsCartanSubalgebra 𝔥) : 𝔥 →ₗ[ℝ] R.derivedCartan 𝔥 :=
  (R.derivedLieProjection.toLinearMap.comp 𝔥.incl.toLinearMap).codRestrict _
    fun x => R.derivedLieProjection_mem_cartan h𝔥 x.2

@[simp]
theorem coe_cartanDerivedProjection (h𝔥 : R.IsCartanSubalgebra 𝔥) (x : 𝔥) :
    (R.cartanDerivedProjection h𝔥 x : 𝔡) = R.derivedLieProjection (x : R.lieAlgebra) := rfl

theorem exists_cartanZero_project_eq (h𝔥 : R.IsCartanSubalgebra 𝔥) (x : R.derivedCartan 𝔥) :
    ∃ y : ↥(𝔥.toSubmodule ⊓ R.lieZeroGroup),
      R.cartanDerivedProjection h𝔥 ⟨y.1, y.2.1⟩ = x := by
  let d : R.lieAlgebra := (x : 𝔡)
  let z : R.lieAlgebra := R.lieSplitProjection d
  have hz : z ∈ R.lieSplitComponent := (R.lieSplitProjection d).2
  have hzCartan : z ∈ 𝔥 := lieSplitComponent_le_of_isCartanSubalgebra h𝔥 hz
  have hzCenter : z ∈ 𝔷 := by
    rw [mem_maxTrivSubmodule]
    intro y
    rw [← lie_skew, R.lie_eq_zero_of_mem_lieSplitComponent_left hz y, neg_zero]
  refine ⟨⟨d - z, 𝔥.sub_mem x.2 hzCartan, R.sub_lieSplitProjection_mem_lieZeroGroup d⟩, ?_⟩
  apply Subtype.ext
  change R.derivedLieProjection (d - z) = (x : 𝔡)
  rw [map_sub, R.derivedLieProjection_coe (x : 𝔡),
    R.derivedLieProjection_eq_zero_of_mem_center hzCenter, sub_zero]

private theorem isLieAbelian_derivedCartan (hh : R.IsThetaStableCartan 𝔥) :
    IsLieAbelian (R.derivedCartan 𝔥) := by
  refine ⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩
  apply Subtype.ext
  change ((⁅((x : 𝔡) : R.lieAlgebra), ((y : 𝔡) : R.lieAlgebra)⁆ : R.lieAlgebra) : A) = 0
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, sub_eq_zero]
  exact (R.commute_of_mem_thetaStableCartan hh x.2 y.2).eq

theorem isCartanSubalgebra_derivedCartan (hh : R.IsThetaStableCartan 𝔥) :
    (R.derivedCartan 𝔥).IsCartanSubalgebra := by
  have := R.isLieAbelian_derivedCartan hh
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  change (x : R.lieAlgebra) ∈ 𝔥
  have h𝔥 : 𝔥.IsCartanSubalgebra := hh.1
  rw [← h𝔥.self_normalizing, LieSubalgebra.mem_normalizer_iff]
  intro y hy
  have hp := R.derivedLieProjection_mem_cartan hh.1 hy
  have hz := R.sub_derivedLieProjection_mem_center y
  have hbracket : ⁅(x : R.lieAlgebra), (R.derivedLieProjection y : R.lieAlgebra)⁆ ∈ 𝔥 :=
    ((R.derivedCartan 𝔥).mem_normalizer_iff x).1 hx _ hp
  have hy' : y = (y - (R.derivedLieProjection y : R.lieAlgebra)) +
      (R.derivedLieProjection y : R.lieAlgebra) := (sub_add_cancel _ _).symm
  nth_rw 1 [hy']
  rw [lie_add, (mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).1 hz
    (x : R.lieAlgebra), zero_add]
  exact hbracket

theorem isCartanSubalgebra_complexifiedDerivedCartan (hh : R.IsThetaStableCartan 𝔥) :
    (R.derivedCartan 𝔥).complexification.IsCartanSubalgebra :=
  LieSubalgebra.isCartanSubalgebra_complexification (R.isCartanSubalgebra_derivedCartan hh)
    (R.isLieAbelian_derivedCartan hh)

/-- The derived ideal inclusion extended to the complexified Lie algebras. -/
def complexDerivedLieInclusion : ℂ ⊗[ℝ] 𝔡 →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  baseChangeHom (K := ℂ) (𝔡).incl

@[simp]
theorem complexDerivedLieInclusion_tmul (z : ℂ) (x : 𝔡) :
    R.complexDerivedLieInclusion (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] (x : R.lieAlgebra) :=
  baseChangeHom_tmul _ _ _

theorem complexDerivedLieInclusion_injective : Function.Injective R.complexDerivedLieInclusion := by
  apply Function.LeftInverse.injective (g := baseChangeHom (K := ℂ) R.derivedLieProjection)
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    rw [R.complexDerivedLieInclusion_tmul, baseChangeHom_tmul, R.derivedLieProjection_coe]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Pull back a complex functional on the derived Cartan to the full real Cartan. -/
def derivedRootOnCartan (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (α : Module.Dual ℂ (R.derivedCartan 𝔥).complexification) : 𝔥 →ₗ[ℝ] ℂ :=
  (α.restrictScalars ℝ).comp
    ((R.derivedCartan 𝔥).complexificationOfReal.comp (R.cartanDerivedProjection h𝔥))

theorem complexDerivedLieInclusion_mem_cartanRootSpace (h𝔥 : R.IsCartanSubalgebra 𝔥)
    {α : Module.Dual ℂ (R.derivedCartan 𝔥).complexification} {x : ℂ ⊗[ℝ] 𝔡}
    (hx : ∀ y : (R.derivedCartan 𝔥).complexification,
      ⁅(y : ℂ ⊗[ℝ] 𝔡), x⁆ = α y • x) :
    R.complexDerivedLieInclusion x ∈ R.cartanRootSpace 𝔥 (R.derivedRootOnCartan h𝔥 α) := by
  apply (R.mem_cartanRootSpace 𝔥).2
  intro y
  let y' := R.cartanDerivedProjection h𝔥 y
  have hz := R.sub_derivedLieProjection_mem_center (y : R.lieAlgebra)
  have hcentral (w : R.complexLieAlgebra) :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] ((y : R.lieAlgebra) - (y' : 𝔡)), w⁆ = 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul z w =>
      have h := (mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).1 hz w
      change ⁅w, (y : R.lieAlgebra) - (y' : 𝔡)⁆ = 0 at h
      rw [LieAlgebra.ExtendScalars.bracket_tmul, ← lie_skew, h, neg_zero, TensorProduct.tmul_zero]
    | add w w' hw hw' => rw [LieRing.lie_add, hw, hw', add_zero]
  have he := hcentral (R.complexDerivedLieInclusion x)
  rw [TensorProduct.tmul_sub, sub_lie, sub_eq_zero] at he
  rw [he, ← R.complexDerivedLieInclusion_tmul, ← LieHom.map_lie]
  have h := hx ((R.derivedCartan 𝔥).complexificationOfReal y')
  rw [LieSubalgebra.coe_complexificationOfReal] at h
  rw [h, map_smul]
  rfl

end Langlands.RealReductive.RealReductiveGroup
