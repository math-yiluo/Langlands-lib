import Langlands.Endoscopy.Weighted.AuxiliarySupport
import Langlands.Endoscopy.Weighted.DiagramTwistedPoint

/-! # Common powers of the ambient and geometric coordinates of a twisted Levi -/

noncomputable section
open SemidirectProduct Topology

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t h a b d e l

section Power
variable {G : Type u} [Group G] {X : Type v} {J : Type w} [Group J] {K : Type t} [Group K]

/-- A group coordinate of a twisted point, without a choice of topology. -/
structure MultiplicativeChart (B : TwistedSpace G X) (i : G →* J) (z : X → J) : Prop where
  left : ∀ a x, z (B.left a x) = i a * z x
  right : ∀ x a, z (B.right x a) = z x * i a

variable {B : TwistedSpace G X} {i : G →* J} {z : X → J} {f : G →* K} {y : X → K}

/-- Compatibility of a positive power at one common origin. -/
def PowerAgreement (i : G →* J) (z : X → J) (f : G →* K) (y : X → K) : Prop :=
  ∃ (o : X) (m : ℕ) (_ : 0 < m) (x : G), z o ^ m = i x ∧ y o ^ m = f x

theorem PowerAgreement.of_torsion (o : X) (hz : IsOfFinOrder (z o)) (hy : IsOfFinOrder (y o)) :
    PowerAgreement i z f y := by
  obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  refine ⟨o, m * n, Nat.mul_pos hm hn, 1, ?_, ?_⟩
  · rw [pow_mul, hm', one_pow, map_one]
  · rw [Nat.mul_comm, pow_mul, hn', one_pow, map_one]

private theorem norm_step (hz : MultiplicativeChart B i z) (o : X) (a g : G) (n : ℕ)
    (hh : z (B.left a o) ^ n = i g * z o ^ n) :
    z (B.left a o) ^ (n+1) = i (a * B.ad o g) * z o ^ (n+1) := by
  have h : z o * i g = i (B.ad o g) * z o := by
    rw [← hz.right, B.right_eq_left_ad, hz.left]
  rw [pow_succ', hh, hz.left, pow_succ', map_mul]
  rw [mul_assoc, ← mul_assoc (z o) (i g), h, mul_assoc, mul_assoc]

/-- The same ordered product of translates of `a` gives both power
corrections, even if neither coordinate preserves a rational origin. -/
theorem PowerAgreement.uniform (p : PowerAgreement i z f y) (hz : MultiplicativeChart B i z)
    (hy : MultiplicativeChart B f y) :
    ∃ m : ℕ, 0 < m ∧ ∀ δ, ∃ x : G, z δ ^ m = i x ∧ y δ ^ m = f x := by
  obtain ⟨o, m, hm, x, hx, hx'⟩ := p
  refine ⟨m, hm, fun δ => ?_⟩
  obtain ⟨a, rfl⟩ := (B.left_bijective o).surjective δ
  have h (n : ℕ) : ∃ g : G, z (B.left a o) ^ n = i g * z o ^ n ∧
      y (B.left a o) ^ n = f g * y o ^ n := by
    induction n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      exact ⟨a * B.ad o g, norm_step hz o a g n hg, norm_step hy o a g n hg'⟩
  obtain ⟨g, hg, hg'⟩ := h m
  exact ⟨g * x, by rw [hg, hx, map_mul], by rw [hg', hx', map_mul]⟩

theorem diagramCoordinate_chart (B : TwistedSpace G X) (o : X) :
    MultiplicativeChart B inl (diagramTwistedCoordinate B o) := by
  constructor
  · intro a x
    have hl : (B.chart o).symm (B.left a x) = a * (B.chart o).symm x := by
      apply (B.chart o).injective
      rw [Equiv.apply_symm_apply]
      change _ = B.left _ o
      rw [B.mul_left, show B.left ((B.chart o).symm x) o = x from (B.chart o).apply_symm_apply _]
    rw [diagramTwistedCoordinate, diagramTwistedCoordinate, hl, map_mul, mul_assoc]
  · intro x a
    have hr : (B.chart o).symm (B.right x a) = (B.chart o).symm x * B.ad o a := by
      apply (B.chart o).injective
      rw [Equiv.apply_symm_apply]
      change _ = B.left _ o
      rw [B.mul_left, ← B.right_eq_left_ad, ← B.commute,
        show B.left ((B.chart o).symm x) o = x from (B.chart o).apply_symm_apply _]
    rw [diagramTwistedCoordinate, diagramTwistedCoordinate, hr, map_mul]
    have ha := inl_aut (φ := MonoidHom.id (MulAut G)) (B.ad o) a
    change inl (B.ad o a) = _ at ha
    rw [ha, map_inv, mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_assoc]

end Power

section Levi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {J : Type h} [Group J] [TopologicalSpace J] {O : CompactOrigin P.R J}
  {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} {B : TwistedSpace G X} {o : X}

/-- Rational points of the Levi in a geometric twisted space, compared at
one point to the ambient realization used by the integral. -/
structure LeviCoordinates (P : InducedRegular.{a,b,d,0,e,0} F) (O : CompactOrigin P.R J)
    (B : TwistedSpace G X) (o : X) where
  incl : ∀ a x, P.L.incl (P.L.P.left a x) = P.R.space.left a.val (P.L.incl x)
  f : P.M →* G
  continuous : Continuous f
  geometric : P.L.X → X
  left : ∀ a x, geometric (P.L.P.left a x) = B.left (f a) (geometric x)
  right : ∀ x a, geometric (P.L.P.right x a) = B.right (geometric x) (f a)
  agreement : PowerAgreement (O.i.comp P.M.subtype) (O.x ∘ P.L.incl)
    (inl.comp f) (diagramTwistedCoordinate B o ∘ geometric)

namespace LeviCoordinates

variable (C : LeviCoordinates P O B o)

include C in
theorem ambient : MultiplicativeChart P.L.P (O.i.comp P.M.subtype) (O.x ∘ P.L.incl) := by
  constructor
  · intro a x
    exact (congrArg O.x (C.incl a x)).trans (O.compatible.left _ _)
  · intro x a
    have he := P.L.conj a (P.L.P.left a x)
    rw [TwistedSpace.conj, ← P.L.P.mul_left, inv_mul_cancel, P.L.P.one_left,
      C.incl, TwistedSpace.conj, ← P.R.space.mul_left, inv_mul_cancel, P.R.space.one_left] at he
    exact (congrArg O.x he).trans (O.compatible.right _ _)

theorem common :
    ∃ m : ℕ, 0 < m ∧ ∀ δ, ∃ x : P.M, O.x (P.L.incl δ) ^ m = O.i x.val ∧
      diagramTwistedCoordinate B o (C.geometric δ) ^ m = inl (C.f x) := by
  apply C.agreement.uniform C.ambient
  constructor
  · intro a x
    exact (congrArg (diagramTwistedCoordinate B o) (C.left a x)).trans
      ((diagramCoordinate_chart B o).left _ _)
  · intro x a
    exact (congrArg (diagramTwistedCoordinate B o) (C.right x a)).trans
      ((diagramCoordinate_chart B o).right _ _)

theorem closed (O : CompactOrigin P.R J) : IsClosedEmbedding (O.i.comp P.M.subtype) := by
  have _ := P.top.t2
  have h : IsClosed (P.M : Set P.R.G) := by
    rw [P.levi]
    exact Set.isClosed_centralizer _
  exact O.compatible.embedding.comp h.isClosedEmbedding_subtypeVal

end LeviCoordinates
end Levi
end Langlands.Endoscopy.Weighted.Unramified
