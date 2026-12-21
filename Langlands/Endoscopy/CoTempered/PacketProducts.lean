import Langlands.Endoscopy.CoTempered.MixedInversions
import Langlands.Endoscopy.CoTempered.FourProducts

/-! # Weyl products at the regular imaginary points of the packet diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining

universe g r w
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}

namespace WeylSystemOn
variable {W : Type w} [Group W] (S : WeylSystemOn.{g,r,w} G W)

private theorem align {A B C : Inducing.{g,r} G} {a b c d : W}
    (x : S.available A B a) (y : S.available B C b)
    (z : S.available A C c) (z' : S.available A C d) (h : c = d)
    (p : WeylValue.Compatible (S.value x) (S.value y) (S.value z)) :
    WeylValue.Compatible (S.value x) (S.value y) (S.value z') := by
  subst d
  exact p

/-- Identify the final lift data using commutation in the Weyl group,
before passing to the normalized operator product law. -/
theorem four (X : Rectangle.{g,r} G) (w₁ w₂ u : W) (hc : Commute u w₁)
    (a : S.Represents w₂ X.reorder) (b : S.Represents w₁ X.long)
    (c : S.Represents u X.bottom) (s : S.Represents (w₂⁻¹ * u * w₂) X.sorted)
    (a' : S.Represents w₂ X.reorder') (b' : S.Represents w₁ X.long') :
    Nonempty X.FourProducts := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  obtain ⟨z, hz⟩ := c
  obtain ⟨v, hv⟩ := s
  obtain ⟨x', hx'⟩ := a'
  obtain ⟨y', hy'⟩ := b'
  obtain ⟨l, hl⟩ := S.product x y
  obtain ⟨r, hr⟩ := S.product v x'
  obtain ⟨d, hd⟩ := S.product l z
  obtain ⟨d', hd'⟩ := S.product r y'
  have h : w₁ * (w₂ * (w₂⁻¹ * u * w₂)) = u * (w₁ * w₂) := by
    rw [← mul_assoc w₂, ← mul_assoc w₂, mul_inv_cancel, one_mul, ← mul_assoc, ← hc.eq, mul_assoc]
  exact ⟨⟨S.value x, S.value y, S.value z, S.value v, S.value x', S.value y',
    S.value l, S.value r, S.value d, hl, hd, hr, S.align r y' d' d h hd',
    hx, hy, hz, hv, hx', hy'⟩⟩

end WeylSystemOn

namespace Mixed.UpperSeries
open BlockOrders
variable {b : ℕ+} {k : ℕ} (Y : UpperSeries.{g,r} b k K) (e : Fin k → ℝ)

/-- The denominators attached to the six crossings in a single labeled
basis. Only the first five have a regularity condition at the mark. -/
structure MatrixFactors where
  n : ℕ
  labels : Fin n → Coordinate b k
  A : Y.P₂.RationalArrow Y.P₁ Y.reorder
  B : Y.P₁.RationalArrow Y.P₀ Y.long
  C : Y.P₂.RationalArrow (Y.P₂.translate Y.w₂) Y.sorted
  A' : (Y.P₂.translate Y.w₂).RationalArrow Y.wP₁ Y.reorder'
  B' : Y.wP₁.RationalArrow Y.wP₀ Y.long'
  D : Y.P₀.RationalArrow Y.wP₀ Y.bottom
  rA : RootDenominator labels e (BlockOrders.sorted (exponent labels e) (wings labels))
    (middle (exponent labels e) (wings labels)) A.den
  rB : RootDenominator labels e (middle (exponent labels e) (wings labels))
    (BlockOrders.bottom (exponent labels e) (wings labels)) B.den
  rC : RootDenominator labels e (BlockOrders.sorted (exponent labels e) (wings labels))
    (BlockOrders.sorted (exponent labels e) (-wings labels)) C.den
  rA' : RootDenominator labels e (BlockOrders.sorted (exponent labels e) (-wings labels))
    (middle (exponent labels e) (-wings labels)) A'.den
  rB' : RootDenominator labels e (middle (exponent labels e) (-wings labels))
    (BlockOrders.bottom (exponent labels e) (-wings labels)) B'.den
  rD : RootDenominator labels e (BlockOrders.bottom (exponent labels e) (wings labels))
    (BlockOrders.bottom (exponent labels e) (-wings labels)) D.den
  ha : rA.Regular
  hb : rB.Regular
  hc : rC.Regular
  ha' : rA'.Regular
  hb' : rB'.Regular

namespace MatrixFactors
variable {Y e} (R : Y.MatrixFactors e)

def presentation : Y.Presentations e :=
  ⟨R.A, R.B, R.C, R.A', R.B', R.D, R.rA.atZero .left R.ha, R.rB.atZero .long R.hb,
    R.rC.atZero .top R.hc, R.rA'.atZero .right R.ha', R.rB'.atZero .translated R.hb',
    R.rD.unit, R.rD.entire, R.rD.nonzero, R.rD.bottomFactors.choose, R.rD.bottomFactors.choose_spec⟩

def denominator (p : Parameters b k) :=
  R.A.den p * R.B.den p * R.C.den p * R.A'.den p * R.B'.den p * R.D.den p

theorem denominator_eq (p : Parameters b k) : R.denominator p =
    R.presentation.common p * poles (R.presentation.roots.map Euler.factor) p := by
  change _ * R.presentation.dotted.den p = _
  rw [R.presentation.factor, ← mul_assoc]
  rfl

/-- One Weyl system at each admissible imaginary parameter suffices.
The auxiliary exceptional function need not be nonzero at the mark. -/
def Imaginary (W : Type w) [Group W] (g₀ : Parameters b k → ℂ) : Prop :=
  ∀ p, (∀ i, (p i).re = 0) → g₀ p ≠ 0 → R.denominator p ≠ 0 →
    ∃ (w₁ w₂ u : W) (_ : Commute u w₁) (S : WeylSystemOn.{g,r,w} G W),
      S.Represents w₂ (Y.reorder p) ∧ S.Represents w₁ (Y.long p) ∧
      S.Represents u (Y.bottom p) ∧ S.Represents (w₂⁻¹ * u * w₂) (Y.sorted p) ∧
      S.Represents w₂ (Y.reorder' p) ∧ S.Represents w₁ (Y.long' p)

theorem products {W : Type w} [Group W] {g₀ : Parameters b k → ℂ} (h : R.Imaginary W g₀)
    (p : Parameters b k) (hp : ∀ i, (p i).re = 0) (hg : g₀ p ≠ 0)
    (hd : R.presentation.common p * poles (R.presentation.roots.map Euler.factor) p ≠ 0) :
    Nonempty (Y.rectangle p).FourProducts := by
  obtain ⟨w₁, w₂, u, hc, S, ha, hb, h₀, hs, ha', hb'⟩ := h p hp hg
    ((R.denominator_eq p).symm ▸ hd)
  exact S.four (Y.rectangle p) w₁ w₂ u hc ha hb h₀ hs ha' hb'

end MatrixFactors
end Mixed.UpperSeries
end Langlands.Endoscopy.CoTempered.MainDiagram
