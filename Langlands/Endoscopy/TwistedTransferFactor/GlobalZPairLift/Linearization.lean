import Langlands.GroupTheory.CocycleSplittingUniversal
import Langlands.Endoscopy.TwistedTransferFactor.ZPairInduction

/-! # Linearizing a cocycle on a class extension -/

noncomputable section
namespace Langlands.NormalizedTwoCocycle.SplittingModule

open Extension

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module

variable {G A : Type} [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]
  (c : NormalizedTwoCocycle G A)

local instance integralAction (V : Type) [CommGroup V] : Module Scalars.{0} (Additive V) :=
  ULift.module

-- View the splitting representation as the product carrying its topology.
local notation "extensionSymbol" =>
  (@id (c.Extension → Carrier (G := G) (A := A)) (symbol c))

theorem universal_mul (x y : c.Extension) :
    extensionSymbol (x * y) =
      (show Carrier (G := G) (A := A) from (splitting c).ρ x.right (extensionSymbol y)) + extensionSymbol x :=
  (symbol_mul c x y).trans (add_comm _ _)

theorem universal_inl (a : A) : extensionSymbol (inl c a) = (Additive.ofMul a, 0) := by
  simp [symbol]

theorem universal_section (g : G) : extensionSymbol (sectionMap c g) = (0, augmentationCocycle g) := rfl

/-- A homomorphism out of the splitting group is determined by the universal cocycle. -/
theorem universal_ext {P : Type} [AddCommGroup P]
    {l r : Carrier (G := G) (A := A) →+ P}
    (h : ∀ x, l (extensionSymbol x) = r (extensionSymbol x)) : l = r := by
  apply AddMonoidHom.ext
  rintro ⟨a,i⟩
  have he : (a,i) = extensionSymbol (inl c a.toMul) +
      ∑ g : G, (i.val g).down • extensionSymbol (sectionMap c g⁻¹) := by
    rw [universal_inl]
    apply Prod.ext
    · simp [universal_section, Prod.fst_sum]
    · change i = (0 : Ideal G) + (∑ g : G, (i.val g).down • extensionSymbol (sectionMap c g⁻¹)).2
      rw [zero_add, Prod.snd_sum]
      refine Eq.trans (augmentationCocycle_sum i).symm (Finset.sum_congr rfl fun g _ => ?_)
      change _ = (i.val g).down • augmentationCocycle g⁻¹
      rw [← Int.cast_smul_eq_zsmul Scalars.{0}]
      rfl
  rw [he, map_add, map_add, map_sum, map_sum]
  simp only [map_zsmul, h]

variable {Q : Type} [CommGroup Q] [MulDistribMulAction G Q]

private def extendSection (f : c.Extension → Q) : (G → Scalars.{0}) →ₗ[Scalars.{0}] Additive Q where
  toFun v := ∑ g, v g • Additive.ofMul (f (sectionMap c g⁻¹))
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [smul_smul, Finset.smul_sum]

omit [MulDistribMulAction G Q] in
private theorem extendSection_delta (f : c.Extension → Q) (g : G) :
    extendSection c f (delta G g) = Additive.ofMul (f (sectionMap c g⁻¹)) := by
  classical
  change (∑ a, delta G g a • Additive.ofMul (f (sectionMap c a⁻¹))) = _
  rw [Finset.sum_eq_single g]
  · rw [show delta G g g = 1 by simp [delta], one_smul]
  · intro a _ ha
    rw [show delta G g a = 0 by simp [delta, ha], zero_smul]
  · simp

/-- A crossed homomorphism factors equivariantly through the splitting module. -/
theorem linearize (f : c.Extension → Q)
    (hf : ∀ x y, f (x * y) = x.right • f y * f x) :
    ∃ l : Carrier (G := G) (A := A) →+ Additive Q,
      (∀ x, l (extensionSymbol x) = Additive.ofMul (f x)) ∧
      (∀ g b, (l ((splitting c).ρ g b)).toMul = g • (l b).toMul) := by
  have h₁ : f 1 = 1 := by
    have he := hf 1 1
    rw [one_mul, Extension.one_right, one_smul] at he
    exact (mul_left_cancel ((mul_one _).trans he)).symm
  let k : A →* Q := MonoidHom.mk' (fun a => f (inl c a)) (by
    intro a b
    rw [map_mul, hf, inl_right, one_smul, mul_comm])
  let l : Carrier (G := G) (A := A) →+ Additive Q :=
    k.toAdditive.comp (AddMonoidHom.fst _ _) +
      (extendSection c f).toAddMonoidHom.comp
        ((coordinateSum G).ker.subtype.toAddMonoidHom.comp (AddMonoidHom.snd _ _))
  have he (x) : l (extensionSymbol x) = Additive.ofMul (f x) := by
    change Additive.ofMul (f (inl c x.left)) +
      extendSection c f (augmentationCocycle x.right).val = _
    rw [augmentationCocycle_val, map_sub, extendSection_delta, extendSection_delta,
      inv_inv, inv_one, show sectionMap c 1 = 1 from rfl, h₁,
      show Additive.ofMul (1 : Q) = 0 from rfl, sub_zero]
    have hx := hf (inl c x.left) (sectionMap c x.right)
    rw [inl_mul_sectionMap, inl_right, one_smul, mul_comm] at hx
    rw [hx]
    rfl
  refine ⟨l, he, fun g b => ?_⟩
  let t : Q →* Q := ⟨⟨fun q => g • q, smul_one g⟩, fun x y => smul_mul' g x y⟩
  have ht : l.comp ((splitting c).ρ g).toAddMonoidHom = t.toAdditive.comp l := by
    apply universal_ext c
    intro x
    have hs := he (sectionMap c g * x)
    rw [universal_mul, sectionMap_right, map_add, he, hf, sectionMap_right] at hs
    simp only [AddMonoidHom.comp_apply, he]
    exact add_right_cancel (show _ + Additive.ofMul (f (sectionMap c g)) = _ from hs)
  exact congrArg Additive.toMul (DFunLike.congr_fun ht b)

variable [TopologicalSpace A] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace (Ideal G)] [DiscreteTopology (Ideal G)]

omit [DiscreteTopology (Ideal G)] in
theorem continuous_universal : Continuous extensionSymbol :=
  (show Continuous (fun x : c.Extension => Additive.ofMul x.left) from
    continuous_left c).prodMk
      ((continuous_of_discreteTopology (f := augmentationCocycle)).comp (continuous_right c))

omit [DiscreteTopology G] in
/-- Continuity can be tested on the image of the universal cocycle. -/
theorem continuous_linearized {P : Type} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] (l : Carrier (G := G) (A := A) →+ P)
    (h : Continuous (l ∘ extensionSymbol)) : Continuous l := by
  have h₀ : Continuous (fun a : Additive A => l (a, 0)) := by
    have hc := h.comp (continuous_inl c)
    simp only [Function.comp_def, universal_inl] at hc
    exact hc
  have h₁ : Continuous (fun i : Ideal G => l (0,i)) := continuous_of_discreteTopology
  convert (h₀.comp continuous_fst).add (h₁.comp continuous_snd) using 1
  funext b
  simp [← map_add]

end Langlands.NormalizedTwoCocycle.SplittingModule
