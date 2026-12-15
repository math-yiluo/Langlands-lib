import Langlands.Analysis.Local.QuotientMeasure
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Twisted spaces of points and unweighted orbital integrals

The bitorsor and its adjoint automorphisms follow Mœglin–Waldspurger I.1.1,
pp. 2–3. Conjugation follows the right action convention of the trace formula.
-/

noncomputable section

namespace Langlands.Endoscopy

open MeasureTheory QuotientIntegration

universe u v

/-- Commuting simply transitive actions, with no chosen origin. -/
structure TwistedSpace (G : Type u) (X : Type v) [Group G] where
  nonempty : Nonempty X
  left : G → X → X
  right : X → G → X
  one_left : ∀ p, left 1 p = p
  right_one : ∀ p, right p 1 = p
  mul_left : ∀ x y p, left (x * y) p = left x (left y p)
  right_mul : ∀ p x y, right p (x * y) = right (right p x) y
  commute : ∀ x p y, right (left x p) y = left x (right p y)
  left_bijective : ∀ p, Function.Bijective (fun x => left x p)
  right_bijective : ∀ p, Function.Bijective (right p)

namespace TwistedSpace

variable {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)

/-- The element with coordinate `x` is `xδ`. -/
def chart (δ : X) : G ≃ X := Equiv.ofBijective _ (B.left_bijective δ)

/-- The right orbit map `g ↦ δg`. -/
def rightChart (δ : X) : G ≃ X := Equiv.ofBijective _ (B.right_bijective δ)

/-- The automorphism characterized by `δg = ad(δ)(g)δ`. -/
def ad (δ : X) : G ≃* G where
  toEquiv := (B.rightChart δ).trans (B.chart δ).symm
  map_mul' x y := by
    have h (g : G) : B.left ((B.chart δ).symm (B.right δ g)) δ = B.right δ g :=
      (B.chart δ).apply_symm_apply _
    apply (B.chart δ).injective
    change B.left ((B.chart δ).symm (B.right δ (x * y))) δ =
      B.left ((B.chart δ).symm (B.right δ x) * (B.chart δ).symm (B.right δ y)) δ
    rw [h, B.mul_left, h, ← B.commute, h, B.right_mul]

/-- Right conjugation `x⁻¹ p x`. -/
def conj (x : G) (p : X) : X := B.right (B.left x⁻¹ p) x

/-- Conjugacy by an element of `H`, in particular by `G` for `H = ⊤`. -/
def IsConjugate (H : Subgroup G) (p q : X) : Prop := ∃ x ∈ H, B.conj x p = q

theorem conj_mul (x y : G) (p : X) : B.conj (x * y) p = B.conj y (B.conj x p) := by
  simp only [conj, mul_inv_rev, B.mul_left, B.right_mul, B.commute]

/-- The full point centralizer, i.e. the stabilizer for conjugation. -/
def centralizer (p : X) : Subgroup G where
  carrier := {x | B.conj x p = p}
  one_mem' := by change B.conj 1 p = p; rw [conj, inv_one, B.one_left, B.right_one]
  mul_mem' := by
    intro x y hx hy
    change B.conj x p = p at hx
    change B.conj (x * y) p = p
    rw [B.conj_mul, hx]
    exact hy
  inv_mem' := by
    intro x hx
    change B.conj x p = p at hx
    change B.conj x⁻¹ p = p
    calc B.conj x⁻¹ p = B.conj x⁻¹ (B.conj x p) := congrArg (B.conj x⁻¹) hx.symm
      _ = p := by rw [← B.conj_mul, mul_inv_cancel, conj, inv_one, B.one_left, B.right_one]

/-- Descent of the orbit function to cosets `Z(p) x`. -/
def orbitFunction (p : X) {A : Type*} (f : X → A) : LeftQuotient (B.centralizer p) → A :=
  descend (B.centralizer p) (fun x => f (B.conj x p)) (fun c x => by
    have hc : B.conj c.val p = p := c.property
    rw [B.conj_mul, hc])

/-- The total integral for `ω = 1`. Compatibility is imposed in comparisons. -/
def orbitalIntegral (p : X) [MeasurableSpace (LeftQuotient (B.centralizer p))]
    (ν : Measure (LeftQuotient (B.centralizer p))) (f : X → ℂ) : ℂ :=
  ∫ q, B.orbitFunction p f q ∂ν

/-- The model `Gθ`, using the coordinate of `xθ` as its underlying point. -/
def ofAut (θ : G ≃* G) : TwistedSpace G G where
  nonempty := ⟨1⟩
  left x p := x * p
  right p x := p * θ x
  one_left := one_mul
  right_one p := by rw [map_one, mul_one]
  mul_left := mul_assoc
  right_mul p x y := by rw [map_mul, mul_assoc]
  commute x p y := mul_assoc x p (θ y)
  left_bijective p := (Equiv.mulRight p).bijective
  right_bijective p := (θ.toEquiv.trans (Equiv.mulLeft p)).bijective

variable [TopologicalSpace G] [TopologicalSpace X]

/-- Both actions are continuous and their orbit maps are open. -/
structure IsTopological : Prop where
  continuous_left : Continuous (fun z : G × X => B.left z.1 z.2)
  continuous_right : Continuous (fun z : X × G => B.right z.1 z.2)
  open_left : ∀ p, IsOpenMap (fun x => B.left x p)
  open_right : ∀ p, IsOpenMap (B.right p)

/-- The left coordinate chart as a homeomorphism. -/
def chartHomeomorph (h : B.IsTopological) (δ : X) : G ≃ₜ X :=
  (B.chart δ).toHomeomorphOfContinuousOpen
    (h.continuous_left.comp (continuous_id.prodMk continuous_const)) (h.open_left δ)

/-- Topological automorphism in the chosen chart. -/
def continuousAd (h : B.IsTopological) (δ : X) : G ≃ₜ* G :=
  let e := (B.rightChart δ).toHomeomorphOfContinuousOpen
    (h.continuous_right.comp (continuous_const.prodMk continuous_id)) (h.open_right δ)
  { toMulEquiv := B.ad δ
    continuous_toFun := ((B.chartHomeomorph h δ).symm.continuous.comp e.continuous)
    continuous_invFun := e.symm.continuous.comp (B.chartHomeomorph h δ).continuous }

/-- Continuous automorphisms with continuous inverse give topological models. -/
theorem ofAut_isTopological [IsTopologicalGroup G] (θ : G ≃ₜ* G) :
    (ofAut θ.toMulEquiv).IsTopological where
  continuous_left := continuous_fst.mul continuous_snd
  continuous_right := continuous_fst.mul (θ.continuous.comp continuous_snd)
  open_left p := (Homeomorph.mulRight p).isOpenMap
  open_right p := (Homeomorph.mulLeft p).isOpenMap.comp θ.toHomeomorph.isOpenMap

end TwistedSpace
end Langlands.Endoscopy
