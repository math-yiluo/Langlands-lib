import Langlands.Endoscopy.Real.ProductRealTorusCocycle

/-! # Compact torus cocycle classes and the chamber correction -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Parameter Weil.Archimedean CM

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {n : ℕ}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil n}

/-- A continuous Weil cocycle in the dual of the product of compact circles. -/
structure TorusCocycle (s : Shape) where
  coord : Index s → CircleCocycle

namespace TorusCocycle

open CircleCocycle

variable (c d : TorusCocycle s)

/-- Simultaneous dual conjugation. -/
def Cohomologous : Prop := ∃ t : Coordinates s, ∀ i w,
  (c.coord i).val w = (if w.parity then t i ^ 2 else 1) * (d.coord i).val w

/-- The product of the descended characters on the axes. -/
def character : Torus s →ₜ* ℂˣ where
  toFun z := ∏ i, (c.coord i).character (z i)
  map_one' := by simp
  map_mul' z w := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun i _ =>
    (c.coord i).character.continuous.comp (continuous_apply i)

theorem character_axis (i : Index s) (z : Circle) : c.character (axis i z) = (c.coord i).character z := by
  change ∏ j, (c.coord j).character (if j = i then z else 1) = _
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj; simp [hj]

theorem character_ratio (i : Index s) (z : ComplexWeil) :
    c.character (axis i (ratio z)) = (c.coord i).res z := by
  rw [character_axis, CircleCocycle.character_ratio]

theorem cohomologous_iff : c.Cohomologous d ↔ c.character = d.character := by
  have h : c.Cohomologous d ↔ ∀ i, (c.coord i).Cohomologous (d.coord i) := by
    constructor
    · rintro ⟨t, ht⟩ i
      exact ⟨t i, ht i⟩
    · intro he
      choose t ht using he
      exact ⟨t, ht⟩
  simp only [h, CircleCocycle.cohomologous_iff]
  constructor
  · intro he
    ext z : 1
    change ∏ i, (c.coord i).character (z i) = ∏ i, (d.coord i).character (z i)
    exact Finset.prod_congr rfl fun i _ => DFunLike.congr_fun (he i) (z i)
  · intro he i
    ext z : 1
    rw [← character_axis, ← character_axis, he]

private def along (χ : Torus s →ₜ* ℂˣ) (i : Index s) : Circle →ₜ* ℂˣ where
  toMonoidHom := χ.toMonoidHom.comp (axis i)
  continuous_toFun := by
    refine χ.continuous.comp (continuous_pi fun j => ?_)
    change Continuous (fun z : Circle => if j = i then z else 1)
    by_cases he : j = i <;> simp [he, continuous_const]
    exact continuous_id

/-- Normalized representative with all coordinates trivial at the Weil lift. -/
def ofCharacter (χ : Torus s →ₜ* ℂˣ) : TorusCocycle s :=
  ⟨fun i => CircleCocycle.ofCharacter (along χ i)⟩

theorem character_ofCharacter (χ : Torus s →ₜ* ℂˣ) : (ofCharacter χ).character = χ := by
  ext z : 1
  have hz : (∏ i, axis i (z i)) = z := by
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [axis]
    · intro i _ hi; simp [axis, Ne.symm hi]
  change ∏ i, (CircleCocycle.ofCharacter (along χ i)).character (z i) = _
  simp only [CircleCocycle.character_ofCharacter]
  change ∏ i, χ (axis i (z i)) = _
  rw [← map_prod, hz]

/-- The relation used in the quotient is dual conjugation. -/
def classRel (s : Shape) : Setoid (TorusCocycle s) where
  r := Cohomologous
  iseqv := by
    refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b e} h k => ?_⟩
    · exact (a.cohomologous_iff a).mpr rfl
    · exact (b.cohomologous_iff a).mpr ((a.cohomologous_iff b).mp h).symm
    · exact (a.cohomologous_iff e).mpr (((a.cohomologous_iff b).mp h).trans
        ((b.cohomologous_iff e).mp k))

/-- The ordinary character correspondence for the compact product. -/
def correspondence (s : Shape) : Quotient (classRel s) ≃ (Torus s →ₜ* ℂˣ) where
  toFun := Quotient.lift character fun a b h => (a.cohomologous_iff b).mp h
  invFun χ := Quotient.mk _ (ofCharacter χ)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a => exact Quotient.sound (((ofCharacter a.character).cohomologous_iff a).mpr
        (character_ofCharacter _))
  right_inv := character_ofCharacter

/-- Representative for an integral signed weight in the fixed chamber convention. -/
def ofWeights (e : Index s → ℤ) : TorusCocycle s :=
  ofCharacter ⟨torusBase e, continuous_torusBase e⟩

theorem character_ofWeights (e : Index s → ℤ) :
    (ofWeights e).character.toMonoidHom = torusBase e := by
  rw [ofWeights, character_ofCharacter]

theorem cohomologous_ofWeights (e : Index s → ℤ) :
    c.Cohomologous (ofWeights e) ↔ c.character.toMonoidHom = torusBase e := by
  rw [cohomologous_iff, ← character_ofWeights e]
  exact ⟨fun h => congrArg ContinuousMonoidHom.toMonoidHom h,
    fun h => ContinuousMonoidHom.ext fun z => DFunLike.congr_fun h z⟩

/-- The chamber shift multiplies the Weil coordinate by the ratio to the power `ρᵢ`. -/
def corrected (i : Index s) : CircleCocycle :=
  let b := CircleCocycle.ofCharacter (show Circle →ₜ* ℂˣ from {
    toFun z := Circle.toUnits (z ^ rhoIndex i)
    map_one' := by simp
    map_mul' z w := by rw [mul_zpow, map_mul]
    continuous_toFun := by
      apply Units.continuous_iff.mpr
      have hp : Continuous (fun z : Circle => z ^ rhoIndex i) :=
        (continuous_id : Continuous (id : Circle → Circle)).zpow (rhoIndex i)
      refine ⟨hp.subtype_val, ?_⟩
      simp only [← map_inv]
      exact hp.inv.subtype_val })
  { val := fun w => (c.coord i).val w * b.val w
    continuous := (c.coord i).continuous.mul b.continuous
    mul := by
      intro u v
      rw [CircleCocycle.mul, b.mul, mul_mul_mul_comm]
      split <;> simp [mul_comm] }

theorem corrected_res (i : Index s) (z : ComplexWeil) :
    (c.corrected i).res z = c.character (axis i (ratio z)) * Circle.toUnits (ratio z ^ rhoIndex i) := by
  rw [c.character_ratio]; rfl

theorem corrected_circle (i : Index s) (z : Circle) :
    (c.corrected i).res (Circle.toUnits z) = basedWeight c.character.toMonoidHom i z := by
  rw [corrected_res, ratio_circle]
  change _ * Circle.toUnits ((z ^ 2) ^ rhoIndex i) = _ * Circle.toUnits (z ^ (2 * rhoIndex i))
  rw [← zpow_natCast (n := 2), ← zpow_mul]
  rfl

theorem corrected_ofWeights (e : Index s → ℤ) (i : Index s) (z : ComplexWeil) :
    ((ofWeights e).corrected i).res z = Circle.toUnits (ratio z ^ e i) := by
  rw [corrected_res]
  change (ofWeights e).character.toMonoidHom (axis i (ratio z)) * _ = _
  rw [character_ofWeights, torusBase_axis, ← map_mul, ← zpow_add, sub_add_cancel]

/-- The standard trace on the complex subgroup, with opposite weights paired. -/
def standardTrace (z : ComplexWeil) : ℂ :=
  (↑(s.NO % 2) : ℂ) + ∑ i, (((c.corrected i).res z : ℂ) + (↑(((c.corrected i).res z)⁻¹) : ℂ))

theorem standardTrace_circle : c.standardTrace ∘ Circle.toUnits = basedTrace c.character.toMonoidHom := by
  funext z
  simp only [Function.comp_apply, standardTrace, corrected_circle, basedTrace]

theorem standardTrace_iff (hx : Discrete D x k) (hf : AngularFactors s x α β) :
    c.standardTrace ∘ Circle.toUnits = weilCircleTrace β ↔
      ∃ e : Index s → ℤ, c.Cohomologous (ofWeights e) ∧ SignedSpectrum x e := by
  rw [standardTrace_circle, basedTrace_iff hx hf]
  simp only [cohomologous_ofWeights]

end TorusCocycle

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
