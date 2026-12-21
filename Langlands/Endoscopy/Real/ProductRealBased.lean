import Langlands.Endoscopy.Real.ProductRealFactors

/-! # Reading a compact torus character from the standard angular trace -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Parameter Weil.Archimedean CM

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {n : ℕ}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil n}

/-- Coordinates of the half sum for the frame's positive system. -/
def rhoIndex (j : Index s) : ℤ := ((j.val + s.NO % 2 : ℕ) : ℤ)

/-- Inclusion of one circle into the compact torus. -/
def axis (i : Index s) : Circle →* Torus s where
  toFun z j := if j = i then z else 1
  map_one' := by ext; simp
  map_mul' z w := by funext j; simp only [Pi.mul_apply]; split <;> simp

/-- Restriction of the chamber-based embedding to the unit circle, in one
standard coordinate. The conjugate ratio on the circle is the square. -/
def basedWeight (χ : Torus s →* ℂˣ) (j : Index s) : Circle →* ℂˣ where
  toFun z := χ (axis j (z ^ 2)) * Circle.toUnits (z ^ (2 * rhoIndex j))
  map_one' := by simp
  map_mul' z w := by rw [mul_pow, map_mul, map_mul, mul_zpow, map_mul, mul_mul_mul_comm]

def basedTrace (χ : Torus s →* ℂˣ) (z : Circle) : ℂ :=
  ((s.NO % 2 : ℕ) : ℂ) + ∑ j, ((basedWeight χ j z : ℂ) + (↑((basedWeight χ j z)⁻¹) : ℂ))

/-- Ordinary torus character of weight `e - ρ`. -/
def torusBase (e : Index s → ℤ) : Torus s →* ℂˣ where
  toFun t := ∏ j, Circle.toUnits (t j ^ (e j - rhoIndex j))
  map_one' := by simp
  map_mul' t v := by simp only [Pi.mul_apply, mul_zpow, map_mul, Finset.prod_mul_distrib]

theorem torusBase_axis (e : Index s → ℤ) (i : Index s) (z : Circle) :
    torusBase e (axis i z) = Circle.toUnits (z ^ (e i - rhoIndex i)) := by
  change ∏ j, Circle.toUnits ((if j = i then z else 1) ^ (e j - rhoIndex j)) = _
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h; simp [h]

theorem torusBase_injective : Function.Injective (torusBase (s := s)) := by
  intro e f h
  funext j
  have hj : e j - rhoIndex j = f j - rhoIndex j := by
    apply zpow_separate
    intro z
    have he := DFunLike.congr_fun h (axis j z)
    rw [torusBase_axis, torusBase_axis] at he
    exact Circle.ext (congrArg Units.val he)
  exact sub_left_inj.mp hj

theorem continuous_torusBase (e : Index s → ℤ) : Continuous (torusBase e) := by
  change Continuous (fun t : Torus s => ∏ j, Circle.toUnits (t j ^ (e j - rhoIndex j)))
  apply continuous_finsetProd
  intro j _
  apply Units.continuous_iff.mpr
  refine ⟨((continuous_apply j).zpow _).subtype_val, ?_⟩
  simp only [← map_inv]
  exact (((continuous_apply j : Continuous (fun t : Torus s => t j)).zpow
    (e j - rhoIndex j)).inv).subtype_val

private theorem split_power (a b : ℤ) (z : Circle) :
    Circle.toUnits ((z ^ 2) ^ (a - b)) * Circle.toUnits (z ^ (2 * b)) =
      Circle.toUnits (z ^ (2 * a)) := by
  rw [← map_mul, ← zpow_natCast (n := 2), ← zpow_mul, ← zpow_add]
  congr 2
  push_cast
  ring

theorem basedWeight_torusBase (e : Index s → ℤ) (i : Index s) (z : Circle) :
    basedWeight (torusBase e) i z = Circle.toUnits (z ^ (2 * e i)) := by
  change torusBase e (axis i (z ^ 2)) * _ = _
  rw [torusBase_axis, split_power]

theorem basedTrace_torusBase (e : Index s → ℤ) : basedTrace (torusBase e) = circleTrace e := by
  funext z
  simp only [basedTrace, basedWeight_torusBase, circleTrace, circleWeight, MonoidHom.coe_mk,
    OneHom.coe_mk, mul_neg, zpow_neg, Circle.coe_inv, Units.val_inv_eq_inv_val]
  rfl

private def counts {I : Type} [Fintype I] (f g : I → Circle →* ℂ) : (Circle →* ℂ) →₀ ℂ :=
  ∑ j, (Finsupp.single (f j) 1 + Finsupp.single (g j) 1)

private theorem counts_ne {I : Type} [Fintype I] (f g : I → Circle →* ℂ) (i : I) :
    counts f g (f i) ≠ 0 := by
  suffices 0 < (counts f g (f i)).re from fun h => by
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  rw [counts, Finsupp.finsetSum_apply, Complex.re_sum]
  apply Finset.sum_pos'
  · intro j _
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  · refine ⟨i,Finset.mem_univ _,?_⟩
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
    split <;> norm_num

private theorem basedWeight_integral {χ : Torus s →* ℂˣ} {f : Index s → ℤ}
    (h : basedTrace χ = circleTrace f) (i : Index s) :
    ∃ a : ℤ, ∀ z : Circle, basedWeight χ i z = Circle.toUnits (z ^ (2 * a)) := by
  let u := fun j => (Units.coeHom ℂ).comp (basedWeight χ j)
  let v := fun j => (Units.coeHom ℂ).comp (basedWeight χ j)⁻¹
  have hm : counts u v = counts (fun j => circleWeight (f j)) (fun j => circleWeight (-f j)) := by
    apply linearIndependent_monoidHom Circle ℂ
    funext z
    simp only [counts, map_sum, map_add, Finsupp.linearCombination_single, one_smul,
      Finset.sum_apply, Pi.add_apply]
    exact add_left_cancel (congrFun h z)
  have he : ∃ a, u i = circleWeight a := by
    by_contra! hn
    apply counts_ne u v i
    rw [hm, counts, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [(hn _).symm]
  obtain ⟨a,ha⟩ := he
  exact ⟨a,fun z => Units.ext (DFunLike.congr_fun ha z)⟩

theorem exists_torusBase {χ : Torus s →* ℂˣ} {f : Index s → ℤ}
    (h : basedTrace χ = circleTrace f) : ∃ e : Index s → ℤ, χ = torusBase e := by
  choose e he using basedWeight_integral h
  have ha (j : Index s) (y : Circle) : χ (axis j y) = Circle.toUnits (y ^ (e j - rhoIndex j)) := by
    obtain ⟨z,hz⟩ := (Circle.isQuotientCoveringMap_zpow 2).surjective y
    change z ^ (2 : ℤ) = y at hz
    norm_cast at hz
    subst y
    exact mul_right_cancel ((he j z).trans (split_power (e j) (rhoIndex j) z).symm)
  refine ⟨e,MonoidHom.ext fun t => ?_⟩
  have ht : (∏ j, axis j (t j)) = t := by
    funext i
    rw [Finset.prod_apply, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [axis]
    · intro j _ hj; simp [axis, Ne.symm hj]
  conv_lhs => rw [← ht, map_prod]
  exact Finset.prod_congr rfl fun j _ => ha j (t j)

theorem basedTrace_iff (hx : Discrete D x k) (hf : AngularFactors s x α β)
    (χ : Torus s →* ℂˣ) : basedTrace χ = weilCircleTrace β ↔
      ∃ e : Index s → ℤ, χ = torusBase e ∧ SignedSpectrum x e := by
  constructor
  · intro h
    let f := hx.chamber.exponent (1,fun _ => false)
    have he : circleTrace f = weilCircleTrace β := (hf.circleTrace_iff hx f).mpr
      (hx.chamber.signedSpectrum hx _)
    obtain ⟨e,rfl⟩ := exists_torusBase (h.trans he.symm)
    rw [basedTrace_torusBase, hf.circleTrace_iff hx] at h
    exact ⟨e,rfl,h⟩
  · rintro ⟨e,rfl,he⟩
    rw [basedTrace_torusBase, hf.circleTrace_iff hx]
    exact he

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
