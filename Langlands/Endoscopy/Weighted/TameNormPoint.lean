import Langlands.Endoscopy.Weighted.TameKummerField
import Langlands.Endoscopy.Weighted.TameRootNonzero
import Langlands.Endoscopy.Weighted.ArithmeticTorusValue
import Langlands.Geometry.Building.Kottwitz.CompositumUniformizer
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameRange

/-! # The inertia family of the chosen root in a Kummer field -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open LocalGalois LocalGalois.Separable Henniart.Laumon IsLocalRing ValuativeRel
open Langlands.ClassFieldTheory.Local

set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [Finite k] {F : Type*} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F

/-- The uniformizer of the frame as a unit. -/
def FieldFrame.uniformizerUnit (A : FieldFrame k F) : Fˣ :=
  Units.mk0 A.uniformizer A.uniformizer_ne_zero

/-- The uniformizer of the frame has normalized order `1`. -/
theorem FieldFrame.normalizedUnitOrder_uniformizerUnit (A : FieldFrame k F) :
    normalizedUnitOrder F (.ofMul A.uniformizerUnit) = 1 :=
  KazhdanPatterson.toAdd_orderHom_of_ord (k := 1)
    (by rw [FieldFrame.uniformizerUnit, Units.val_mk0, A.ord_uniformizer]; rfl)

variable (B : TameFrame A) (n : TameIndex (ringChar k))

/-- The chosen root `ϖ_n` as a unit of the Kummer field `E_n`. -/
def TameFrame.kummerRootUnit : (B.kummerField n)ˣ :=
  Units.mk0 ⟨B.root n, B.root_mem_kummerField n⟩
    (fun h => B.root_ne_zero n (congrArg Subtype.val h))

open scoped Classical in
/-- The family `r ↦ r(ϖ_n)` on `Gal(E_n/F(μ_n))`, extended by `1`. -/
def TameFrame.inertiaFamily (r : Gal(B.kummerField n/F)) : Additive (B.kummerField n)ˣ :=
  if r ∈ B.kummerInertia n then
    Additive.ofMul (Units.map (r : B.kummerField n →ₐ[F] B.kummerField n).toMonoidHom
      (B.kummerRootUnit n))
  else 0

/-- The inertia family is equivariant for inertia. -/
theorem TameFrame.inertiaFamily_equivariant (i : separableInertia F)
    (r : Gal(B.kummerField n/F)) :
    B.inertiaFamily n (i.val.restrictNormal (B.kummerField n) * r) =
      Additive.ofMul (Units.map (i.val.restrictNormal (B.kummerField n)).toMonoidHom
        (B.inertiaFamily n r).toMul) := by
  classical
  have hi := B.restrictNormal_mem_kummerInertia n i.prop
  by_cases hr : r ∈ B.kummerInertia n
  · have hir := (B.kummerInertia n).mul_mem hi hr
    simp only [TameFrame.inertiaFamily, hr, hir, ↓reduceIte, toMul_ofMul]
    exact congrArg Additive.ofMul (Units.ext rfl)
  · have hir : i.val.restrictNormal (B.kummerField n) * r ∉ B.kummerInertia n := by
      intro h
      apply hr
      have h' := (B.kummerInertia n).mul_mem ((B.kummerInertia n).inv_mem hi) h
      rwa [inv_mul_cancel_left] at h'
    simp only [TameFrame.inertiaFamily, hr, hir, ↓reduceIte, toMul_zero, map_one, ofMul_one]

/-- The product of the inertia family has the valuation of the uniformizer. -/
theorem TameFrame.inertiaFamily_valuation [Fintype Gal(B.kummerField n/F)] :
    sepClosureValuation F (algebraMap (B.kummerField n) Ω
      ((∏ r, (B.inertiaFamily n r).toMul : (B.kummerField n)ˣ) : B.kummerField n)) =
      sepClosureValuation F (algebraMap F Ω (A.uniformizerUnit : F)) := by
  classical
  let E := B.kummerField n
  let W : Eˣ →* NNReal := (sepClosureValuation F).toMonoidWithZeroHom.toMonoidHom.comp
    ((algebraMap E Ω).toMonoidHom.comp (Units.coeHom E))
  have hW : ∀ u : Eˣ, W u = sepClosureValuation F (algebraMap E Ω (u : E)) := fun _ => rfl
  have hterm : ∀ r, W (B.inertiaFamily n r).toMul =
      if r ∈ B.kummerInertia n then sepClosureValuation F (B.root n) else 1 := by
    intro r
    by_cases hr : r ∈ B.kummerInertia n
    · simp only [TameFrame.inertiaFamily, hr, ↓reduceIte, toMul_ofMul, hW]
      change sepClosureValuation F ((r ⟨B.root n, B.root_mem_kummerField n⟩ : E) : Ω) = _
      rw [← B.liftNormal_kummer n r ⟨B.root n, B.root_mem_kummerField n⟩]
      exact Geometry.Building.Kottwitz.CompositumUniformizer.sepClosureValuation_map F _ _
    · simp only [TameFrame.inertiaFamily, hr, ↓reduceIte, toMul_zero, map_one]
  rw [← hW, map_prod, Finset.prod_congr rfl fun r _ => hterm r, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  have hcard : (Finset.univ.filter fun r => r ∈ B.kummerInertia n).card = n.val := by
    rw [← B.card_kummerInertia n, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, ← map_pow, B.root_pow n]
  rfl

end Langlands.Endoscopy.Weighted
