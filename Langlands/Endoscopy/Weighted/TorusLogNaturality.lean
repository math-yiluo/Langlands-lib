import Langlands.Endoscopy.Weighted.WeylRestriction

/-! # Adjointness for torus pairings constructed by logarithms -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusLogCup
open Principal groupCohomology

variable {G N : Type} [Group G] [CommGroup N] [MulDistribMulAction G N]
  {U V A B R S U' V' A' B' R' S' : Type*}
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  [CommGroup U'] [CommGroup V'] [CommGroup A'] [CommGroup B'] [CommGroup R'] [CommGroup S']
  {X : TorusComplex G U V} {L : TorusComplex G A B} {Y : TorusComplex G R S} {p : L.Map Y}
  {X' : TorusComplex G U' V'} {L' : TorusComplex G A' B'} {Y' : TorusComplex G R' S'}
  {p' : L'.Map Y'} (E : TorusLogCup X p N) (E' : TorusLogCup X' p' N)
  (g : X.Map X') (f : Y'.Map Y)

/-- A lift of the dual map to logarithms and adjointness on integral periods. -/
structure Adjoint where
  log : L'.Map L
  exp₀ : ∀ a, p.f₀ (log.f₀ a) = f.f₀ (p'.f₀ a)
  exp₁ : ∀ b, p.f₁ (log.f₁ b) = f.f₁ (p'.f₁ b)
  left : ∀ (b : p.f₁.ker) (b' : p'.f₁.ker), b.val = log.f₁ b'.val →
    ∀ u, E.left b u = E'.left b' (g.f₀ u)
  right : ∀ (a : p.f₀.ker) (a' : p'.f₀.ker), a.val = log.f₀ a'.val →
    ∀ v, E.right a v = E'.right a' (g.f₁ v)

namespace Adjoint
variable {E E' g f} (D : Adjoint E E' g f) {z : (G → R') × S'} (t : TorusLogarithm p' z)
  (hz : Y'.IsCycle z)

def push : TorusLogarithm p (f.push z) where
  l h := D.log.f₀ (t.l h)
  s := D.log.f₁ t.s
  exp_l h := by rw [D.exp₀, t.exp_l]; rfl
  exp_s := by rw [D.exp₁, t.exp_s]; rfl

theorem cup (x : (G → U) × V) :
    (E.boundary (D.push t) (f.cycle hz)).cup x = (E'.boundary t hz).cup (g.push x) := by
  funext gh
  obtain ⟨h, k⟩ := gh
  let b := (D.push t).b (f.cycle hz) h
  let a := (D.push t).c (f.cycle hz) h k
  have hb : b.val = D.log.f₁ (t.b hz h).val := by
    simp only [b, TorusLogarithm.b, push, map_div, D.log.eq₁, D.log.comm]
  have ha : a.val = D.log.f₀ (t.c hz h k).val := by
    simp only [a, TorusLogarithm.c, push, map_mul, map_div, D.log.eq₀]
  change E.left b (X.act₀ h (x.1 k)) * E.right a (X.act₁ (h * k) x.2) = _
  rw [D.left b _ hb, D.right a _ ha, g.eq₀, g.eq₁]
  rfl

variable (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
  (h₀' : Function.Surjective p'.f₀) (h₁' : Function.Surjective p'.f₁)
  (ι : H2 (Rep.ofMulDistribMulAction G N) →+ Additive ℂˣ)

include D in
theorem natural : TorusComplex.Natural g f (E.pairing h₀ h₁ ι) (E'.pairing h₀' h₁' ι) := by
  intro x z hx hz
  let l := lift h₀' h₁' z
  change E.pair h₀ h₁ ι x (f.push z) = E'.pair h₀' h₁' ι (g.push x) z
  rw [E.pair_eq h₀ h₁ ι (D.push l) hx (f.cycle hz), E'.pair_eq h₀' h₁' ι l (g.cycle hx) hz,
    TorusCupBoundary.value_congr hx (g.cycle hx) (D.cup l hz x)]

end Adjoint

open WeylCup
variable {Γ : Type*} [Group Γ] (π : G →* Γ) {C : TorusComplex Γ U V}
  {C' : TorusComplex Γ U' V'}

/-- Pull the geometric variable back to the group used for the dual variable. -/
def pullPairing (Q : (restrict π C).Pairing Y) : C.Pairing Y where
  pair x y := Q.pair (pull π x) y
  mul_left _ _ _ hx hy h hz := Q.mul_left _ _ _ (cycle π hx) (cycle π hy) (cycle π h) hz
  mul_right _ _ _ hx hy hz h := Q.mul_right _ _ _ (cycle π hx) hy hz h
  change_left _ _ u hx hy h := Q.change_left _ _ u (cycle π hx) hy (cycle π h)
  change_right _ _ a hx hy h := Q.change_right _ _ a (cycle π hx) hy h

def pullMap (m : C.Map C') : (restrict π C).Map (restrict π C') where
  f₀ := m.f₀
  f₁ := m.f₁
  eq₀ h := m.eq₀ (π h)
  eq₁ h := m.eq₁ (π h)
  comm := m.comm
  regular _ _ := trivial

theorem pull_natural (m : C.Map C') (n : Y'.Map Y)
    (Q : (restrict π C).Pairing Y) (Q' : (restrict π C').Pairing Y')
    (h : TorusComplex.Natural (pullMap π m) n Q Q') :
    TorusComplex.Natural m n (pullPairing π Q) (pullPairing π Q') :=
  fun _ _ hx hy => h _ _ (cycle π hx) hy

/-- Impose the original regularity tests on both arguments after computing
the pairing with unrestricted cochains. -/
def onCycles (Q : (restrict π C).Pairing (restrict (MonoidHom.id G) Y)) : C.Pairing Y where
  pair x y := Q.pair (pull π x) (pull (MonoidHom.id G) y)
  mul_left _ _ _ hx hy h hz :=
    Q.mul_left _ _ _ (cycle π hx) (cycle π hy) (cycle π h) (cycle _ hz)
  mul_right _ _ _ hx hy hz h :=
    Q.mul_right _ _ _ (cycle π hx) (cycle _ hy) (cycle _ hz) (cycle _ h)
  change_left _ _ u hx hy h := Q.change_left _ _ u (cycle π hx) (cycle _ hy) (cycle π h)
  change_right _ _ a hx hy h := Q.change_right _ _ a (cycle π hx) (cycle _ hy) (cycle _ h)

theorem onCycles_natural (m : C.Map C') (n : Y'.Map Y)
    (Q : (restrict π C).Pairing (restrict (MonoidHom.id G) Y))
    (Q' : (restrict π C').Pairing (restrict (MonoidHom.id G) Y'))
    (h : TorusComplex.Natural (pullMap π m) (pullMap (MonoidHom.id G) n) Q Q') :
    TorusComplex.Natural m n (onCycles π Q) (onCycles π Q') :=
  fun _ _ hx hy => h _ _ (cycle π hx) (cycle _ hy)

end Langlands.Endoscopy.Weighted.TorusLogCup
