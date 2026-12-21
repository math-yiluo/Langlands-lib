import Langlands.Representation.Aubert.Twisted.Extension

/-! # Comparing representations on two supports exchanged by an involution -/

noncomputable section
namespace Langlands.Aubert.Twisted.IndexTwo

universe g r s t
variable {G : Type g} [Group G] {H : Subgroup G} (D : IndexTwo H)
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {W : Type s} [AddCommGroup W] [Module ℂ W]
    {Y : Type t} [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G Y}

/-- A projection onto the identity support. Its conjugate projects onto the other support. -/
structure Support (ρ : Representation ℂ G V) where
  p : V →ₗ[ℂ] V
  comm : ∀ (h : H) x, p (ρ h x) = ρ h (p x)
  idem : ∀ x, p (p x) = p x
  total : ∀ x, p x + ρ D.ε (p (ρ D.ε x)) = x

/-- A map of the identity supports, written on ambient spaces by extending by zero. -/
structure SupportMap (P : D.Support ρ) (Q : D.Support σ) where
  f : V →ₗ[ℂ] W
  comm : ∀ (h : H) x, f (ρ h x) = σ h (f x)
  source : ∀ x, f (P.p x) = f x
  target : ∀ x, Q.p (f x) = f x

variable {D} {P : D.Support ρ} {Q : D.Support σ} {R : D.Support τ}

/-- Equivariance for the two generators suffices. -/
theorem intertwines_of_component (D : IndexTwo H) (f : V →ₗ[ℂ] W)
    (hc : ∀ (h : H) x, f (ρ h x) = σ h (f x))
    (he : ∀ x, f (ρ D.ε x) = σ D.ε (f x)) (g : G) (x : V) :
    f (ρ g x) = σ g (f x) := by
  rcases D.mem_or g with h | h
  · exact hc ⟨g, h⟩ x
  · have a := hc ⟨g * D.ε, h⟩ (ρ D.ε x)
    change f (ρ (g * D.ε) (ρ D.ε x)) = σ (g * D.ε) (f (ρ D.ε x)) at a
    rwa [he, ← Module.End.mul_apply, ← map_mul, D.mul_mul_self,
      ← Module.End.mul_apply, ← map_mul, D.mul_mul_self] at a

theorem Support.cross (P : D.Support ρ) (x : V) : P.p (ρ D.ε (P.p x)) = 0 := by
  have h := P.total (P.p x)
  rw [P.idem, add_eq_left] at h
  simpa only [D.epsilon_epsilon, map_zero] using congrArg (ρ D.ε) h

namespace SupportMap
variable (a : D.SupportMap P Q)

/-- The map on the other support is forced by the two involutions. -/
def extend : ρ.IntertwiningMap σ where
  toLinearMap := a.f + σ D.ε ∘ₗ a.f ∘ₗ ρ D.ε
  isIntertwining' g := by
    apply LinearMap.ext
    refine intertwines_of_component (ρ := ρ) (σ := σ) D
      (a.f + σ D.ε ∘ₗ a.f ∘ₗ ρ D.ε) ?_ ?_ g
    · intro h x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, a.comm, map_add,
        D.restrict_epsilon, D.conjugation_conjugation]
    · intro x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, D.epsilon_epsilon, add_comm]

theorem extend_apply (x : V) : a.extend x = a.f x + σ D.ε (a.f (ρ D.ε x)) := rfl

theorem extend_first (x : V) : a.extend (P.p x) = a.f x := by
  rw [extend_apply, a.source, ← a.source (ρ D.ε _), P.cross, map_zero, map_zero, add_zero]

theorem extend_second (x : V) : a.extend (ρ D.ε (P.p x)) = σ D.ε (a.f x) := by
  rw [Representation.IntertwiningMap.isIntertwining, extend_first]

theorem extend_projection (x : V) : Q.p (a.extend x) = a.f x := by
  rw [extend_apply, map_add, a.target, ← a.target (ρ D.ε _), Q.cross, add_zero]

theorem ext_first (P : D.Support ρ) {u v : ρ.IntertwiningMap σ}
    (h : ∀ x, u (P.p x) = v (P.p x)) : u = v := by
  apply DFunLike.ext
  intro x
  rw [← P.total x, map_add, map_add, Representation.IntertwiningMap.isIntertwining,
    Representation.IntertwiningMap.isIntertwining, h, h]

theorem extend_unique (u : ρ.IntertwiningMap σ) (h : ∀ x, u (P.p x) = a.f x) :
    u = a.extend := ext_first P fun x => (h x).trans (a.extend_first x).symm

/-- A square of full-group maps needs checking only on the identity support. -/
theorem extend_square (b : D.SupportMap P R) (k : σ.IntertwiningMap τ)
    (h : ∀ x, k (a.f x) = b.f x) : k.comp a.extend = b.extend := by
  apply b.extend_unique
  intro x
  rw [Representation.IntertwiningMap.comp_apply, a.extend_first, h]

theorem extend_retract (b : D.SupportMap Q P) (h : ∀ x, b.f (a.f x) = P.p x) (x : V) :
    b.extend (a.extend x) = x := by
  have e : b.extend.comp a.extend = Representation.IntertwiningMap.id ρ := by
    apply ext_first P
    intro y
    rw [Representation.IntertwiningMap.comp_apply, a.extend_first,
      ← a.target y, b.extend_first, h, Representation.IntertwiningMap.id_apply]
  exact DFunLike.congr_fun e x

/-- Inverse comparisons on one support give a full-group isomorphism. -/
def equiv (b : D.SupportMap Q P) (h : ∀ x, b.f (a.f x) = P.p x)
    (k : ∀ y, a.f (b.f y) = Q.p y) : ρ.Equiv σ where
  toIntertwiningMap := a.extend
  invFun := b.extend
  left_inv := a.extend_retract b h
  right_inv := b.extend_retract a k

end SupportMap

/-- The quotient twist preserves an exchanged pair. -/
def Support.twisted (P : D.Support ρ) : D.Support (Langlands.twist D.character ρ) where
  p := P.p
  comm h x := by
    change P.p ((D.character h : ℂ) • ρ h x) = (D.character h : ℂ) • ρ h (P.p x)
    rw [map_smul, P.comm]
  idem := P.idem
  total x := by
    change P.p x + (D.character D.ε : ℂ) • ρ D.ε (P.p ((D.character D.ε : ℂ) • ρ D.ε x)) = x
    rw [D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_smul,
      neg_one_smul, map_neg, map_neg, neg_neg, P.total]

/-- The identity on the first support extends by minus the identity on the second. -/
def Support.twistEquiv (P : D.Support ρ) : ρ.Equiv (Langlands.twist D.character ρ) := by
  let a : D.SupportMap P P.twisted := {
    f := P.p
    comm := by
      intro h x
      change P.p (ρ h x) = (D.character h : ℂ) • ρ h (P.p x)
      rw [P.comm, D.character_of_mem h.property, Units.val_one, one_smul]
    source := P.idem
    target := P.idem }
  let b : D.SupportMap P.twisted P := {
    f := P.p
    comm := by
      intro h x
      change P.p ((D.character h : ℂ) • ρ h x) = ρ h (P.p x)
      rw [D.character_of_mem h.property, Units.val_one, one_smul, P.comm]
    source := P.idem
    target := P.idem }
  exact a.equiv b P.idem P.idem

theorem Support.twistEquiv_apply (P : D.Support ρ) (x : V) :
    P.twistEquiv x = P.p x - ρ D.ε (P.p (ρ D.ε x)) := by
  change P.p x + (D.character D.ε : ℂ) • ρ D.ε (P.p (ρ D.ε x)) = _
  rw [D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_smul, sub_eq_add_neg]

end Langlands.Aubert.Twisted.IndexTwo
