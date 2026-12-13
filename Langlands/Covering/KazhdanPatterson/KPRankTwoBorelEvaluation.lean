import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearPrincipal
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof

/-! # Evaluation and the Borel coinvariants of ordinary rank-two inductions -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ ((singletons 2).Levi F) V)

local notation "B" => (singletons 2)
local notation "T" => (LocalFieldData.ofInstances F)
local notation "X" => (LocalFieldData.normalizedParabolicInduced T B τ)
local notation "U" => (GeneralLinear.BlockShape.unipotentSubgroup B F)

/-- Evaluation at the identity on the upper unipotent coinvariants of a Borel induction. -/
def rankTwoBorelEvaluation : Jacquet.Coinvariants X U →ₗ[ℂ] V := by
  let e : Induction.SmoothFunctions ((B).parabolic F)
      (twist ((T).parabolicHalfModulus B) (τ.comp ((B).leviProjection F))) →ₗ[ℂ] V :=
    { toFun := fun f => f.val.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Jacquet.lift X U e ?_
  rintro ⟨_, g, hg, rfl⟩
  apply LinearMap.ext
  intro f
  have h := (T).normalizedParabolicInduced_covariant B τ f g 1
  rw [mul_one, show (B).leviProjection F g = 1 from hg, map_one, Units.val_one,
    NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, one_smul, map_one, Module.End.one_apply] at h
  change f.val.val (1 * g.val) = f.val.val 1
  rw [one_mul]
  exact h

/-- A translate followed by evaluation recovers every value of the induced function. -/
theorem rankTwoBorelEvaluation_translate (g : GeneralLinear 2 F)
    (f : Induction.SmoothFunctions ((B).parabolic F)
      (twist ((T).parabolicHalfModulus B) (τ.comp ((B).leviProjection F)))) :
    rankTwoBorelEvaluation τ (Jacquet.mk X U (X g f)) = f.val.val g := by
  change f.val.val (1 * g) = _
  rw [one_mul]

/-- A supercuspidal ordinary Borel induction has zero space. -/
theorem rankTwoBorel_subsingleton_of_supercuspidal (h : GeneralLinear.IsSupercuspidal X) :
    Subsingleton (Induction.SmoothFunctions ((B).parabolic F)
      (twist ((T).parabolicHalfModulus B) (τ.comp ((B).leviProjection F)))) := by
  have hp : (B).parabolic F ≠ ⊤ := by
    intro he
    have hs : Subsingleton (Fin 2) :=
      CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top _ he
    exact not_subsingleton (Fin 2) hs
  have hs := h.2 B hp 1
  rw [CuspidalSupport.conjugateUnipotent_one] at hs
  refine ⟨fun f f' => Subtype.ext (Subtype.ext (funext fun g => ?_))⟩
  rw [← rankTwoBorelEvaluation_translate τ g f, ← rankTwoBorelEvaluation_translate τ g f']
  exact congrArg (rankTwoBorelEvaluation τ) (Subsingleton.elim _ _)

/-- An irreducible ordinary rank-two principal series is not supercuspidal. -/
theorem rankTwoLinearPrincipal_not_supercuspidal (χ : Fin 2 → Fˣ →* ℂˣ)
    (hi : (rankTwoLinearPrincipal χ).IsIrreducible) :
    ¬ GeneralLinear.IsSupercuspidal (rankTwoLinearPrincipal χ) := by
  intro h
  have : Nontrivial (rankTwoLinearPrincipal χ).asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear 2 F)) (rankTwoLinearPrincipal χ).asModule
  exact not_subsingleton (rankTwoLinearPrincipal χ).asModule
    (rankTwoBorel_subsingleton_of_supercuspidal ((B).blockTensor (V := fun _ => ℂ) (rankTwoLines χ)) h)

end Langlands.KazhdanPatterson
