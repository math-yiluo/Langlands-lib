import Langlands.Endoscopy.Real.ProductRealForms
import Langlands.Endoscopy.Real.ProductRealCode
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerStatement

/-! # Irreducible Weil summands of discrete real products -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Parameter.GlobalGL Weil.Archimedean _root_.Matrix

/-- The column representation belonging to one prescribed real row. -/
def rowAction (c : Kind) (l : ℕ) : Representation ℂ RealWeil (Fin c.rank → ℂ) :=
  columnRep (rowRep c l).val

private theorem irreducible_of_span {n : ℕ} [NeZero n] (ρ : Representation ℂ RealWeil (Fin n → ℂ))
    (h : ∀ S : Subrepresentation ρ, ∀ v ∈ S.toSubmodule, v ≠ 0 → ∀ x, x ∈ S.toSubmodule) :
    ρ.IsIrreducible := by
  have hn : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥,⊤,fun e => bot_ne_top (α := Submodule ℂ (Fin n → ℂ))
      (congrArg Subrepresentation.toSubmodule e)⟩
  refine { toNontrivial := hn, eq_bot_or_eq_top := fun S => ?_ }
  by_cases he : S.toSubmodule = ⊥
  · exact .inl (Subrepresentation.toSubmodule_injective he)
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  exact .inr (Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr (h S v hv hv')))

private theorem line_irreducible (ρ : Representation ℂ RealWeil (Fin 1 → ℂ)) : ρ.IsIrreducible := by
  refine irreducible_of_span ρ fun S v hv hv' x => ?_
  have h₀ : v 0 ≠ 0 := fun he => hv' (by funext i; fin_cases i; exact he)
  have he : x = (x 0 / v 0) • v := by
    funext i
    fin_cases i
    exact (div_mul_cancel₀ _ h₀).symm
  rw [he]
  exact S.toSubmodule.smul_mem _ hv

namespace RealPlane

/-- A split complex element distinguishes the two weight lines. -/
private theorem separate {l : ℕ} (hl : 0 < l) :
    ∃ z : ComplexWeil, (angular l z : ℂ) ≠ (angular l (star z) : ℂ) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (3 * l : ℕ))
  have hp : 0 < 3 * l := by omega
  have hr : IsPrimitiveRoot ζ (3 * l) := Complex.isPrimitiveRoot_exp _ hp.ne'
  let z := Units.mk0 ζ (Complex.exp_ne_zero _)
  have hn : ‖(z : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one hp.ne'
  refine ⟨z,fun he => ?_⟩
  rw [angular_star, Units.val_inv_eq_inv_val, angular_apply, hn, Complex.ofReal_one, div_one] at he
  have hh : ζ ^ (l * 2) = 1 := by
    rw [pow_mul, sq]
    exact (congrArg (fun a : ℂ => ζ ^ l * a) he).trans (mul_inv_cancel₀ (pow_ne_zero _ z.ne_zero))
  have hd := Nat.le_of_dvd (by omega : 0 < l * 2) ((hr.pow_eq_one_iff_dvd _).mp hh)
  omega

theorem angular_irreducible {l : ℕ} (hl : 0 < l) : (columnRep (gl (angular l))).IsIrreducible := by
  obtain ⟨z,hz⟩ := separate hl
  let ρ := columnRep (gl (angular l))
  let a : ℂ := angular l z
  let b : ℂ := angular l (star z)
  let c : ℂ := angular l (-1)
  have hc : c ≠ 0 := (angular l (-1)).ne_zero
  have hdiag (v : Fin 2 → ℂ) : ρ (RealWeil.ofComplex z) v = ![a * v 0, b * v 1] := by
    change (gl (angular l) (RealWeil.ofComplex z)).val *ᵥ v = _
    rw [gl_complex]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, a, b]
  have hj (v : Fin 2 → ℂ) : ρ RealWeil.j v = ![v 1, c * v 0] := by
    change (gl (angular l) RealWeil.j).val *ᵥ v = _
    rw [gl_j]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, c]
  refine irreducible_of_span ρ fun S v hv hv' x => ?_
  obtain ⟨u,hu,hu₀⟩ : ∃ u ∈ S.toSubmodule, u 0 ≠ 0 := by
    by_cases h : v 0 = 0
    · refine ⟨ρ RealWeil.j v,S.apply_mem_toSubmodule _ hv,?_⟩
      rw [hj]
      intro he
      apply hv'
      funext i
      fin_cases i
      · exact h
      · exact he
    · exact ⟨v,hv,h⟩
  have he₀ : ![(1 : ℂ),0] ∈ S.toSubmodule := by
    apply (S.toSubmodule.smul_mem_iff (mul_ne_zero (sub_ne_zero.mpr (show a ≠ b from hz)) hu₀)).mp
    have he : ((a - b) * u 0) • ![(1 : ℂ),0] = ρ (RealWeil.ofComplex z) u - b • u := by
      rw [hdiag]
      funext i
      fin_cases i <;> simp [sub_mul]
    rw [he]
    exact S.toSubmodule.sub_mem (S.apply_mem_toSubmodule _ hu) (S.toSubmodule.smul_mem _ hu)
  have he₁ : ![(0 : ℂ),1] ∈ S.toSubmodule := by
    apply (S.toSubmodule.smul_mem_iff hc).mp
    have he : c • ![(0 : ℂ),1] = ρ RealWeil.j ![1,0] := by
      rw [hj]
      funext i
      fin_cases i <;> simp
    rw [he]
    exact S.apply_mem_toSubmodule _ he₀
  have he : x = x 0 • ![(1 : ℂ),0] + x 1 • ![(0 : ℂ),1] := by
    funext i
    fin_cases i <;> simp
  rw [he]
  exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ he₀) (S.toSubmodule.smul_mem _ he₁)

end RealPlane

theorem rowAction_irreducible {c : Kind} {l : ℕ} (h : c.Weight l) : (rowAction c l).IsIrreducible := by
  cases c with
  | line ε => exact line_irreducible _
  | orthogonal => exact RealPlane.angular_irreducible h.1
  | symplectic => exact RealPlane.angular_irreducible (Odd.pos h)

private theorem block_eq_of_equiv {m n : ℕ+} {α : LRep .archimedean RealWeil m}
    {β : LRep .archimedean RealWeil n} (e : (columnRep α.val).Equiv (columnRep β.val)) :
    (⟨m,lClassOf α,1⟩ : Block RealLabels) = ⟨n,lClassOf β,1⟩ := by
  have he : m = n := by
    apply Subtype.ext
    have hd := e.toLinearEquiv.finrank_eq
    simp only [Module.finrank_pi, Fintype.card_fin] at hd
    exact hd
  subst n
  suffices hc : lClassOf α = lClassOf β by rw [hc]
  let g : ComplexGL m := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv)
  refine Quotient.sound ⟨g, fun w => ?_⟩
  change g * α.val w = β.val w * g
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin g = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (e.isIntertwining' w)

universe r

theorem Discrete.rowAction_distinct {s : Shape} {D : RealData.{r} s} {x : RealSum} {k : s.I → ℕ}
    (hx : Discrete D x k) {i j : s.I} (hne : i ≠ j) :
    IsEmpty ((rowAction (s.kind i) (k i)).Equiv (rowAction (s.kind j) (k j))) := by
  refine ⟨fun e => hne ?_⟩
  have he := block_eq_of_equiv (α := rowRep (s.kind i) (k i)) (β := rowRep (s.kind j) (k j)) e
  rw [rowRep_class, rowRep_class] at he
  have hi := (realSum_nodup_iff hx.weights).mp ((weightModel_iff _ _ _).mp hx.weightModel ▸ hx.distinct)
  obtain ⟨hc,hk⟩ := realBlockOf_inj (hx.weights i) (hx.weights j) he
  exact hi (Prod.ext hc hk)

end Langlands.Endoscopy.Real.ProductGlobalization
