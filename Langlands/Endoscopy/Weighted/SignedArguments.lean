import Langlands.Endoscopy.Weighted.SignedWords
import Langlands.Endoscopy.Weighted.DiagramGeometricBoundary
import Langlands.Endoscopy.Weighted.DiagramDualBoundary

/-! # The inversion arguments for signed pinning words -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open Principal WeylCup

namespace PinnedArgument.Row
variable {E : Type*} [Field E] (e : Row)

/-- Sign contributed by a cancelled ambient word in norm coordinates. -/
def outerSign (e : Row) (E : Type*) [Field E] : Eˣ :=
  (-1 : Eˣ) ^ WeilInversion.ambient e.multiple

/-- Sign from the surviving root in the second word. -/
def innerSign (z : Eˣ) : Eˣ :=
  (-1 : Eˣ) ^ (if z = 1 then WeilInversion.ambient e.multiple
    else if e.multiple ∧ z = -1 then 1 else 0)

theorem dual_ratio (z : ℂˣ) :
    WeilInversion.argument e.multiple z / WeilInversion.argument e.multiple z⁻¹ *
      (e.outerSign ℂ / e.innerSign z) = z := by
  rw [WeilInversion.argument_ratio]
  change WeilInversion.sign e.multiple z * z * WeilInversion.sign e.multiple z = z
  rw [mul_right_comm, ← sq, WeilInversion.sign_sq, one_mul]

variable [CharZero E]

theorem argument_ratio (z : Eˣ) :
    e.argument z / e.argument z⁻¹ * (e.outerSign E / e.innerSign z) = z := by
  by_cases hp : z = 1
  · subst z
    simp [outerSign,innerSign]
  by_cases hn : z = -1
  · subst z
    by_cases hm : e.multiple <;> simp [outerSign,innerSign,WeilInversion.ambient,hp,hm]
  have h₁ : (z : E) ≠ 1 := fun h => hp (Units.ext h)
  have h₂ : (z : E) ≠ -1 := fun h => hn (Units.ext h)
  have hi₁ : (z : E)⁻¹ ≠ 1 := by simpa using h₁
  have hi₂ := neg_inv (z : E) h₂
  by_cases hm : e.multiple
  · simp only [outerSign,innerSign,WeilInversion.ambient,hm,hp,hn,argument,exponent,
      ite_true, ite_false, and_false, pow_zero, neg_one_sq, div_one, mul_one,
      zpow_neg, zpow_one, inv_div_inv]
    rw [div_eq_iff_eq_mul]
    apply Units.ext
    simp only [Units.val_mul,Units.val_mk0,Units.val_inv_eq_inv_val,parameter,h₁,h₂,hi₁,hi₂,
      ite_true,ite_false]
    rw [inv_inv, ← neg_sub, neg_sq]
    field_simp
    ring
  · simp only [outerSign,innerSign,WeilInversion.ambient,hm,hp,argument,exponent,
      ite_false, false_and, pow_zero, pow_one, div_one, zpow_one]
    rw [div_mul_eq_mul_div,div_eq_iff_eq_mul]
    apply Units.ext
    simp only [Units.val_mul,Units.val_mk0,Units.val_inv_eq_inv_val,parameter,h₁,hi₁,
      Units.val_neg,Units.val_one,ite_false]
    field_simp
    ring

theorem map_argument (d : MulAut Eˣ) (σ : E →+* E) (hd : ∀ t, (d t : E) = σ t) (z : Eˣ) :
    d (e.argument z) = e.argument (d z) := by
  unfold argument
  rw [map_zpow]
  congr 1
  apply Units.ext
  rw [hd,Units.val_mk0,Units.val_mk0,hd,map_parameter,map_natCast,map_natCast]

end PinnedArgument.Row

namespace DiagramTransferRoots.Placement
open GroupScheme Nonstandard
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ W : Type} [Group Λ] [Group W] {a : DiagramRootSymmetry C Λ}
  {M N : Type*} [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {L : SignedAction W a.orientation.signs}
  {J J' Y : Type*} [Group J] [Group J'] [MulDistribMulAction Λ J]
  {π : J →* J'} (e : a.Pos → PinnedArgument.Row)
  (he : ∀ h i, e (a.orientation.signs.back h i) = e i)

section Geometric
variable {Ω : Type} [Field Ω] [CharZero Ω]
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {B₀ : TwistedSpace J' Y} {T₀ : TwistedCoordinates Z B₀ π}
  {A₀ : Normalizers T₀} {v : N}
  (w : L.Words c.coordinates T₀.j A₀.ambient A₀.lie A₀.g v
    (fun i => (e i).outerSign Ω) (fun i => (e i).innerSign (c.coordinates.root i v)))
  (hd : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t)
  (hr : Z.regular (w.corrected (fun i => (e i).argument)))

def geometricCycle : L.Input c.coordinates :=
  w.input (fun i => (e i).argument) (by
    intro h i z
    rw [he]
    obtain ⟨σ,hσ⟩ := hd h
    exact (e i).map_argument (δ h) σ hσ z) (fun i => (e i).argument_ratio _) hr

def geometricWords (y : Y) (hy : T₀.places y A₀.g v) :
    GeometricInput A₀ (geometricCycle e he w hd hr) where
  y := y
  point := hy
  data := e
  word h := by
    change T₀.j (_ * w.y h) = _
    rw [map_mul,w.ratio]
    rfl

end Geometric

section Dual
variable {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z}
  {j : M →* J} {n m : Λ → J} {g : J} {v : N}
  (w : L.Words c'.coordinates j n m g v
    (fun i => (e i).outerSign ℂ) (fun i => (e i).innerSign (c'.coordinates.root i v)))
  (hr : Z.regular (w.corrected (fun i => WeilInversion.argument (e i).multiple)))

def dualCycle : L.Input c'.coordinates :=
  w.input (fun i => WeilInversion.argument (e i).multiple)
    (by intro h i z; rw [he]; rfl) (fun i => (e i).dual_ratio _) hr

def dualWords (ad : N →* J') (θ : MulAut J') (s₀ : J')
    (hp : ad v = π g * s₀ * (θ (π g))⁻¹) :
    DualInput π (dualCycle e he w hr) where
  j := j
  ad := ad
  θ := θ
  n := n
  m := m
  g := g
  s₀ := s₀
  data := e
  point := hp
  word h := by
    change j (c'.coordinates.inversion h (dualArguments c' e v) * w.y h /
      c'.coordinates.inversion h (dualArguments c' e v)) = _
    rw [mul_div_cancel_left,w.ratio]

end Dual
end DiagramTransferRoots.Placement
end Langlands.Endoscopy.Weighted
