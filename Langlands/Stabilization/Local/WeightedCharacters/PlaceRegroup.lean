import Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacter
import Mathlib.MeasureTheory.Integral.Pi

/-! # Changing the local elliptic Levi spaces in the splitting formula -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open GMFamily MeasureTheory Classical Finset

universe u v w k r i b t x a c e n

variable {Γ : Type c} [PartialOrder Γ] {E : Type e} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ι : Type t} [Fintype ι] {Λ : ι → Type x}
  [∀ v, SemilatticeSup (Λ v)]

/-- The spaces for the local elliptic bottoms, and the tuple `m` of
localizations of the global bottom. The latter gives directions in `U`. -/
structure PlaceRefinement (P : PlaceSpaces Γ (∀ v, Λ v) E) (m : ∀ v, Λ v) where
  B : ∀ v, Λ v → Submodule ℝ E
  join : ∀ v p q, B v (p ⊔ q) = B v p ⊔ B v q
  orthogonal : ∀ v w, v ≠ w → ∀ p q, B w q ≤ (B v p)ᗮ
  total : ∀ l, P.V l = ⨆ v, B v (l v)
  below : P.V m ≤ P.U
  distinct : Function.Injective P.G

namespace PlaceRefinement

variable [FiniteDimensional ℝ E] {P : PlaceSpaces Γ (∀ v, Λ v) E} {m : ∀ v, Λ v}
  (R : PlaceRefinement P m)

/-- The coefficient relative to the localizations of the global Levi. -/
def outer (P : PlaceSpaces Γ (∀ v, Λ v) E) (m : ∀ v, Λ v) (g : Γ) (p : ∀ v, Λ v) : ℝ :=
  if m ≤ p ∧ P.lift p = g then
    measureFactor ((P.V m)ᗮ ⊓ P.U) ((P.V m)ᗮ ⊓ P.V p) ((P.V m)ᗮ ⊓ P.G g)
  else 0

/-- Local descent from the elliptic bottom to `m v` at fixed height. -/
def localSum [∀ v, Fintype (Λ v)] {W : Type k} [Group W] [TopologicalSpace W]
    {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
    {Y : ι → Type b} {g : Γ} (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y (P.d g))
    (z : D.Input) (v : ι) (p : Λ v) (y : Y v) :=
  ∑ l, (LeviTriangle.d (R.B v) p (m v) l : ℂ) * (D.localAt v l).endoscopic (z v l) y

end PlaceRefinement

open PlaceRefinement

/-- The real coefficient calculation in MW VI.4.5, p. 690, and its use
in X.4.7 (2), p. 1199, when the local elliptic bottoms are smaller. -/
def PlaceRegroupStatement : Prop :=
  ∀ {Γ : Type c} [PartialOrder Γ] {E : Type e} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type t} [Fintype ι]
    {Λ : ι → Type x} [∀ v, SemilatticeSup (Λ v)] [∀ v, Fintype (Λ v)]
    {P : PlaceSpaces Γ (∀ v, Λ v) E} {m : ∀ v, Λ v} (R : PlaceRefinement P m) (g : Γ),
    (∀ p l, outer P m g p * (∏ v, LeviTriangle.d (R.B v) (p v) (m v) (l v)) =
      if p = m ⊔ l then P.d g l else 0) ∧
    (∀ l, (∑ p, outer P m g p * ∏ v, LeviTriangle.d (R.B v) (p v) (m v) (l v)) =
      P.d g l) ∧
    ∀ {W : Type k} [Group W] [TopologicalSpace W]
      {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)] {Y : ι → Type b}
      (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y (P.d g)) {H : Type a} [MeasurableSpace H]
      (μ : Measure H) (f : D.A.Q) (z : D.Input), D.Factors f z → D.Compatible f →
      (∀ height : H → ∀ v, Y v, D.Converges μ height f →
        (∀ p, outer P m g p ≠ 0 → Integrable (fun h =>
          ∏ v, R.localSum D z v (p v) (height h v)) μ) ∧
        D.endoscopic μ height f = ∑ p, (outer P m g p : ℂ) * ∫ h,
          ∏ v, R.localSum D z v (p v) (height h v) ∂μ) ∧
      ∀ {T : ι → Type n} [∀ v, MeasurableSpace (T v)] (ν : ∀ v, Measure (T v))
        [∀ v, SigmaFinite (ν v)] (y : H → ∀ v, T v → Y v),
        let ρ := μ.prod (Measure.pi ν)
        let height := fun a : H × (∀ v, T v) => fun v => y a.1 v (a.2 v)
        D.Converges ρ height f →
        D.endoscopic ρ height f = ∑ p, (outer P m g p : ℂ) * ∫ h,
          ∏ v, ∫ s, R.localSum D z v (p v) (y h v s) ∂ν v ∂μ

end Langlands.Stabilization.Local.WeightedCharacters
