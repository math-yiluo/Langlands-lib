import Langlands.Representation.Archimedean.GKModuleProduct
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # Products of admissible Fréchet representations -/

noncomputable section

open Filter Langlands.Archimedean Langlands.FiniteVectors
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- The product with the coordinatewise action. -/
def FrechetRepresentation.prod (π τ : FrechetRepresentation.{v, w} G) :
    FrechetRepresentation.{v, w} G where
  Space := π.Space × τ.Space
  locallyConvexSpace := by
    change LocallyConvexSpace ℝ (π.Space × τ.Space)
    infer_instance
  action :=
    { toFun := fun g => (π.action g).prodMap (τ.action g)
      map_one' := ContinuousLinearMap.ext fun x => by
        change (π.action 1 x.1, τ.action 1 x.2) = x
        simp only [map_one, one_apply_eq_self]
      map_mul' := fun g h => ContinuousLinearMap.ext fun x => by
        change (π.action (g * h) x.1, τ.action (g * h) x.2) =
          (π.action g (π.action h x.1), τ.action g (τ.action h x.2))
        simp only [map_mul, mul_apply_eq_comp] }
  continuous_action :=
    (π.continuous_action.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (τ.continuous_action.comp (continuous_fst.prodMk continuous_snd.snd))

variable {π τ : FrechetRepresentation.{v, w} G} {K : Subgroup G}

/-- Admissibility is preserved by binary products. -/
theorem FrechetRepresentation.isAdmissibleLC_prod (hπ : IsAdmissibleLC π.action K)
    (hτ : IsAdmissibleLC τ.action K) : IsAdmissibleLC (π.prod τ).action K := by
  change IsAdmissibleGKModule (Representation.prod (π.linearRepresentation.comp K.subtype)
    (τ.linearRepresentation.comp K.subtype))
  exact IsAdmissibleGKModule.prod hπ hτ

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "P" => π.prod τ
local notation "Hπ" => harishChandraSpace R π
local notation "Hτ" => harishChandraSpace R τ
local notation "HP" => harishChandraSpace R P
local notation "ρπ" => π.linearRepresentation.comp R.maximalCompact.subtype
local notation "ρτ" => τ.linearRepresentation.comp R.maximalCompact.subtype

variable (hπ : IsAdmissibleLC π.action R.maximalCompact)
  (hτ : IsAdmissibleLC τ.action R.maximalCompact)

include hπ hτ in
private theorem mem_harishChandraSpace_prod (x : π.Space × τ.Space) :
    x ∈ HP ↔ x.1 ∈ Hπ ∧ x.2 ∈ Hτ := by
  rw [harishChandraSpace_eq_kFiniteVectors R P (FrechetRepresentation.isAdmissibleLC_prod hπ hτ),
    harishChandraSpace_eq_kFiniteVectors R π hπ, harishChandraSpace_eq_kFiniteVectors R τ hτ]
  let r := Representation.prod ρπ ρτ
  change IsFiniteVector r x ↔
    IsFiniteVector ρπ x.1 ∧ IsFiniteVector ρτ x.2
  let fst : r.IntertwiningMap ρπ :=
    ⟨LinearMap.fst ℂ π.Space τ.Space, fun _ => rfl⟩
  let snd : r.IntertwiningMap ρτ :=
    ⟨LinearMap.snd ℂ π.Space τ.Space, fun _ => rfl⟩
  exact ⟨fun h => ⟨h.map fst, h.map snd⟩, fun h => finiteVector_prod h.1 h.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Harish-Chandra space of the product is the product of the
Harish-Chandra spaces. -/
def harishChandraProdEquiv : (↥Hπ × ↥Hτ) ≃ₗ[ℂ] HP where
  toFun x :=
    let y : π.Space × τ.Space := (x.1.val, x.2.val)
    ⟨y, (mem_harishChandraSpace_prod (π := π) (τ := τ) R hπ hτ y).2 ⟨x.1.2, x.2.2⟩⟩
  invFun x :=
    let y : π.Space × τ.Space := x.val
    let hy := (mem_harishChandraSpace_prod (π := π) (τ := τ) R hπ hτ y).1 x.2
    (⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩)
  left_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp]
theorem coe_harishChandraProdEquiv (x : ↥Hπ × ↥Hτ) :
    (harishChandraProdEquiv R hπ hτ x).val =
      ((x.1 : π.Space), (x.2 : τ.Space)) := rfl

/-- The product identification intertwines the compact actions. -/
theorem harishChandraProdEquiv_compact
    {ρ : Representation ℂ R.maximalCompact Hπ} {σ : Representation ℂ R.maximalCompact Hτ}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Hπ}
    {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Hτ}
    (hHCπ : IsHarishChandraModuleOf R π ρ dπ) (hHCτ : IsHarishChandraModuleOf R τ σ dτ)
    (k : R.maximalCompact) (x : ↥Hπ × ↥Hτ) :
    harishChandraProdEquiv R hπ hτ (Representation.prod ρ σ k x) =
      harishChandraKAction R P k (harishChandraProdEquiv R hπ hτ x) :=
  Subtype.ext (Prod.ext (hHCπ.1 k x.1) (hHCτ.1 k x.2))

set_option backward.isDefEq.respectTransparency false in
/-- The product identification intertwines the complexified Lie actions. -/
theorem harishChandraProdEquiv_lie
    {ρ : Representation ℂ R.maximalCompact Hπ} {σ : Representation ℂ R.maximalCompact Hτ}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Hπ}
    {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Hτ}
    (hHCπ : IsHarishChandraModuleOf R π ρ dπ) (hHCτ : IsHarishChandraModuleOf R τ σ dτ)
    (X : R.complexLieAlgebra) (x : ↥Hπ × ↥Hτ) :
    harishChandraProdEquiv R hπ hτ (gkProductLie dπ dτ X x) =
      harishChandraLieAction R P X (harishChandraProdEquiv R hπ hτ x) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul c X =>
    let y : (P).Space := (x.1.val, x.2.val)
    have hprod : HasLieDerivativeFrechet R P X y
        ((dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x.1 : π.Space), (dτ ((1 : ℂ) ⊗ₜ[ℝ] X) x.2 : τ.Space)) :=
      (R.hasLieDerivativeFrechet_dπ hHCπ X x.1).prodMk_nhds
        (R.hasLieDerivativeFrechet_dπ hHCτ X x.2)
    have ht : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    apply Subtype.ext
    rw [harishChandraLieAction_tmul, gkProductLie_apply, ht, map_smul, map_smul]
    change c • ((dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x.1 : π.Space), (dτ ((1 : ℂ) ⊗ₜ[ℝ] X) x.2 : τ.Space)) =
      c • lieDerivativeFrechet R P X y
    rw [hprod.lieDerivativeFrechet_eq]

end Langlands.RealReductive
