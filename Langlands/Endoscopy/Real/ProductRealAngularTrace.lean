import Langlands.Endoscopy.Real.ProductRealCircle

/-! # The circle trace of the real orthogonal Weil summands -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix CM Blocks Cartan

universe u
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum} {n : ℕ}
  {β γ : LRep .archimedean RealWeil n}

/-- The trace on the unit circle inside the complex subgroup of the real Weil group. -/
def weilCircleTrace (β : LRep .archimedean RealWeil n) (z : Circle) : ℂ :=
  trace (β.val (RealWeil.ofComplex (Circle.toUnits z))).val

theorem weilCircleTrace_congr (h : lClassOf β = lClassOf γ) :
    weilCircleTrace β = weilCircleTrace γ := by
  obtain ⟨g,hg⟩ := Quotient.exact h
  change ComplexGL n at g
  funext z
  let t := RealWeil.ofComplex (Circle.toUnits z)
  have he : g * β.val t = γ.val t * g := hg t
  have ht : γ.val t = g * β.val t * g⁻¹ := by rw [he, mul_inv_cancel_right]
  change trace (β.val t).val = trace (γ.val t).val
  rw [ht, Units.val_mul, Units.val_mul, trace_units_conj]

theorem weilCircleTrace_twist (ε : ℤˣ) :
    weilCircleTrace (twistL (RealLine.sign ε) β) = weilCircleTrace β := by
  funext z
  let t := RealWeil.ofComplex (Circle.toUnits z)
  change trace (GeneralLinear.scalar (1 : ℂˣ) * β.val t).val = trace (β.val t).val
  rw [map_one, one_mul]

private def pair (a : ℕ) (z : Circle) : ℂ :=
  circleWeight (a : ℤ) z + circleWeight (-(a : ℤ)) z

private theorem pair_zero (z : Circle) : pair 0 z = 2 := by
  simp [pair, circleWeight]; norm_num

private theorem trace_plane {l : ℕ} (hl : Even l) (z : Circle) :
    weilCircleTrace (rowRep .orthogonal l) z = pair (l / 2) z := by
  have hd : (2 : ℤ) * ((l / 2 : ℕ) : ℤ) = l := by
    have := hl.two_dvd
    omega
  change trace (RealPlane.gl (RealPlane.angular l) (RealWeil.ofComplex (Circle.toUnits z))).val = _
  rw [RealPlane.gl_complex, trace_fin_two_of, RealPlane.angular_star, Units.val_inv_eq_inv_val,
    RealPlane.angular_apply]
  change ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ l + (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ l)⁻¹ = _
  simp only [Circle.norm_coe, Complex.ofReal_one, div_one, pair, circleWeight, MonoidHom.coe_mk,
    OneHom.coe_mk, mul_neg, hd, _root_.zpow_neg, zpow_natCast, Circle.coe_inv, Circle.coe_pow]

private theorem trace_line (ε : ℤˣ) (l : ℕ) (z : Circle) :
    weilCircleTrace (rowRep (.line ε) l) z = 1 := by
  change trace (RealLine.gl ε (RealWeil.ofComplex (Circle.toUnits z))).val = _
  rw [trace_fin_one]
  rfl

private def planeInclusion (s : Shape) : Orthogonal s ↪ OrthogonalSide s where
  toFun i := ⟨i.val, by rw [i.property]; decide⟩
  inj' _ _ h := Subtype.ext (congrArg (fun i : OrthogonalSide s => i.val) h)

private theorem sum_planes (hx : Discrete D x k) (z : Circle) :
    (∑ i : Orthogonal s, (pair (k i.1 / 2) z - 2)) =
      ∑ i : OrthogonalSide s,
        (weilCircleTrace (rowRep (s.kind i.1) (k i.1)) z - ((s.rank i.1 : ℕ) : ℂ)) := by
  refine Fintype.sum_of_injective _ (planeInclusion s).injective _ _ ?_ ?_
  · intro i hi
    have ho : s.kind i.1 ≠ .orthogonal := fun h => hi ⟨⟨i.1,h⟩,rfl⟩
    have hs := i.property
    unfold Shape.rank
    cases h : s.kind i.1 with
    | line ε => rw [trace_line]; norm_num [Kind.rank]
    | orthogonal => exact (ho h).elim
    | symplectic => exact (hs h).elim
  · intro i
    have hw := hx.weights i.1
    change _ = weilCircleTrace (rowRep (s.kind i.1) (k i.1)) z - ((s.rank i.1 : ℕ) : ℂ)
    rw [i.property] at hw
    rw [Shape.rank, i.property, trace_plane hw.2]
    norm_num [Kind.rank]

private theorem sum_chamber (C : Chamber s k) (z : Circle) :
    (∑ i : Orthogonal s, (pair (k i.1 / 2) z - 2)) =
      circleTrace (fun j => (C.weight j : ℤ)) z - (s.NO : ℂ) := by
  have hs : (∑ i : Orthogonal s, (pair (k i.1 / 2) z - 2)) =
      ∑ j, (pair (C.weight j) z - 2) := by
    refine Fintype.sum_of_injective _ C.place.injective _ _ ?_ ?_
    · intro j hj
      rw [C.extra j hj, pair_zero, sub_self]
    · intro i
      rw [C.plane]
  have hn : (s.NO : ℂ) = ((s.NO % 2 : ℕ) : ℂ) + 2 * ((s.NO / 2 : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div s.NO 2).symm
  rw [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hn]
  change (∑ j, pair (C.weight j) z) - _ =
    ((s.NO % 2 : ℕ) : ℂ) + (∑ j, pair (C.weight j) z) - _
  ring

variable {q : Fin n ≃ OIndex s}

theorem Blocks.Assembled.weilCircleTrace_eq
    (h : Assembled (fun i : OrthogonalSide s => rowRep (s.kind i.1) (k i.1)) q β)
    (hx : Discrete D x k) (C : Chamber s k) :
    weilCircleTrace β = circleTrace (fun j => (C.weight j : ℤ)) := by
  funext z
  let t := RealWeil.ofComplex (Circle.toUnits z)
  let M := fun i : OrthogonalSide s => ((rowRep (s.kind i.1) (k i.1)).val t).val
  have he : trace (matrix q M) = trace (blockDiagonal' M) := by
    exact Fintype.sum_equiv q _ _ (fun _ => rfl)
  have hd : (∑ i : OrthogonalSide s, ((s.rank i.1 : ℕ) : ℂ)) = (s.NO : ℂ) := by
    have hc := card_OIndex s
    rw [Fintype.card_sigma] at hc
    simp only [Fintype.card_fin] at hc
    exact_mod_cast hc
  have hs := (sum_planes hx z).symm.trans (sum_chamber C z)
  rw [Finset.sum_sub_distrib, hd] at hs
  change trace (β.val t).val = _
  rw [h t, he, trace_blockDiagonal']
  rw [sub_left_inj] at hs
  exact hs

theorem Blocks.Assembled.circleTrace_iff
    (h : Assembled (fun i : OrthogonalSide s => rowRep (s.kind i.1) (k i.1)) q β)
    (hx : Discrete D x k) (e : Index s → ℤ) :
    circleTrace e = weilCircleTrace β ↔ SignedSpectrum x e := by
  rw [h.weilCircleTrace_eq hx hx.chamber, hx.chamber.circleTrace_iff hx]

end Langlands.Endoscopy.Real.ProductGlobalization
