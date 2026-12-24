import Langlands.Endoscopy.Weighted.CocharacterComplex

/-! # Period evaluation and adjointness from cocharacter squares -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CocharacterComplex
open Principal LatticeExponential WeylCup groupCohomology

variable {W Γ N U V U' V' X Y X' Y' : Type} [Group W] [Group Γ]
  [CommGroup N] [MulDistribMulAction W N] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {D : CocharacterComplex W X Y}
  {D' : CocharacterComplex W X' Y'} {C : TorusComplex Γ U V} {C' : TorusComplex Γ U' V'}
  {π : W →* Γ}

/-- Evaluation of integral forms on geometric points in the two degrees. -/
structure Evaluation (D : CocharacterComplex W X Y) (C : TorusComplex Γ U V)
    (π : W →* Γ) (N : Type) [CommGroup N] [MulDistribMulAction W N] where
  left : Forms X ℤ →* U →* N
  right : Forms Y ℤ →* V →* N
  eq_left : ∀ w a u, left (formMap (D.act₀ w⁻¹).toAddMonoidHom a) (C.act₀ (π w) u) =
    w • left a u
  eq_right : ∀ w a v, right (formMap (D.act₁ w⁻¹).toAddMonoidHom a) (C.act₁ (π w) v) =
    w • right a v
  differential : ∀ a u, left (formMap D.d a) u = right a (C.d u)

namespace Evaluation
variable (E : D.Evaluation C π N) (E' : D'.Evaluation C' π N)

/-- Integral forms are the periods of the cocharacter exponential. -/
def cup (reg : (W → Dual Y) → Prop) : TorusLogCup (restrict π C) (D.exponential reg) N where
  left := E.left.comp (period X)
  right := E.right.comp (period Y)
  eq_left w a u := by
    change E.left (period X (TorusLogarithm.act₁ (D.exponential reg) w a)) (C.act₀ (π w) u) =
      w • E.left (period X a) u
    rw [period_map (D.act₀ w⁻¹).toAddMonoidHom
      (TorusLogarithm.act₁ (D.exponential reg) w a) a rfl, E.eq_left]
  eq_right w a v := by
    change E.right (period Y (TorusLogarithm.act₀ (D.exponential reg) w a)) (C.act₁ (π w) v) =
      w • E.right (period Y a) v
    rw [period_map (D.act₁ w⁻¹).toAddMonoidHom
      (TorusLogarithm.act₀ (D.exponential reg) w a) a rfl, E.eq_right]
  adj a u := by
    change E.left (period X (TorusLogarithm.d (D.exponential reg) a)) u =
      E.right (period Y a) (C.d u)
    rw [period_map D.d (TorusLogarithm.d (D.exponential reg) a) a rfl, E.differential]

/-- In the two degrees the geometric maps are adjoint to pullback of integral forms. -/
structure Compatible (g : C.Map C') (f : D.Map D') : Prop where
  left : ∀ a u, E.left (formMap f.f₀ a) u = E'.left a (g.f₀ u)
  right : ∀ a v, E.right (formMap f.f₁ a) v = E'.right a (g.f₁ v)

variable {E E'} {g : C.Map C'} {f : D.Map D'}
  {reg : (W → Dual Y) → Prop} {reg' : (W → Dual Y') → Prop}
  (H : E.Compatible E' g f) (hr : ∀ z, reg' z → reg (dualMap f.f₁ ∘ z))

/-- The logarithm map and both period identities are induced by the same square. -/
def Compatible.adjoint (H : E.Compatible E' g f) : TorusLogCup.Adjoint (E.cup reg) (E'.cup reg')
    (TorusLogCup.pullMap π g) (TorusLogCup.pullMap (MonoidHom.id W) (f.dual hr)) where
  log := f.logarithms
  exp₀ := exp_map f.f₁
  exp₁ := exp_map f.f₀
  left b b' hb u := by
    change E.left (period X b) u = E'.left (period X' b') (g.f₀ u)
    rw [period_map f.f₀ b b' hb, H.left]
  right a a' ha v := by
    change E.right (period Y a) v = E'.right (period Y' a') (g.f₁ v)
    rw [period_map f.f₁ a a' ha, H.right]

variable [Module.Free ℤ X] [Module.Free ℤ Y] [Module.Free ℤ X'] [Module.Free ℤ Y']
  (inv : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)

/-- Pair via the period-one exponential in both degrees. -/
def pairing (E : D.Evaluation C π N) (reg : (W → Dual Y) → Prop) : C.Pairing (D.dual reg) :=
  TorusLogCup.onCycles π ((E.cup reg).pairing (exp_surjective Y) (exp_surjective X) inv)

include H in
theorem Compatible.natural : TorusComplex.Natural g (f.dual hr) (pairing inv E reg)
    (pairing inv E' reg') := by
  apply TorusLogCup.onCycles_natural
  exact (Compatible.adjoint hr H).natural _ _ _ _ inv

end Evaluation
end Langlands.Endoscopy.Weighted.CocharacterComplex
