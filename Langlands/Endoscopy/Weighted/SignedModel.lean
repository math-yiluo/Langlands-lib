import Langlands.Endoscopy.Weighted.SignedDefect
import Langlands.Endoscopy.Weighted.WeylSpecialization

/-! # A common model from signed root coordinates and simple reflections -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology

variable {Γ H : Type} [Group Γ] [Group H] {I : Type*} [Fintype I] {s : RootSigns H I}

/-- The reference action preserves signs. Together with the Weyl group
it generates the common action group. -/
structure SignedAction (Γ : Type) [Group Γ] (s : RootSigns H I) where
  K : Type*
  [groupK : Group K]
  J : Type*
  matrix : CoxeterMatrix J
  cs : CoxeterSystem matrix K
  ρ : K →* H
  j : Γ →* H
  α : Γ →* MulAut K
  preserves : ∀ g i, s.neg (j g) i = false
  simple : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
    j g * ρ (cs.simple b) = ρ (cs.simple c) * j g
  factors : ∀ h, ∃ k g, h = ρ k * j g

attribute [instance] SignedAction.groupK
namespace SignedAction
variable (P : SignedAction Γ s)

def generators : Set H := Set.range P.j ∪ Set.range (fun b => P.ρ (P.cs.simple b))

omit [Fintype I] in
theorem generates : Submonoid.closure P.generators = ⊤ := by
  refine top_unique fun h hh => ?_
  clear hh
  obtain ⟨k,g,rfl⟩ := P.factors h
  refine Submonoid.mul_mem _ ?_ (Submonoid.subset_closure (Or.inl ⟨g,rfl⟩))
  induction k using P.cs.simple_induction with
  | simple b => exact Submonoid.subset_closure (Or.inr ⟨b,rfl⟩)
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul a b ha hb => rw [map_mul]; exact Submonoid.mul_mem _ ha hb

variable {U V F : Type*} [CommGroup U] [CommGroup V] [CommGroup F]
  {X : TorusComplex H U V} {a : H →* MulAut F} (r : s.Coordinates a X)

/-- Only the original coordinates are supplied. The equation on the right
by a simple reflection includes all inversions cancelled by that step. -/
structure Input where
  x : H → U
  point : V
  regular : X.regular x
  base : ∀ h g, x (h * P.j g) = x h * X.act₀ h (x (P.j g))
  simple : ∀ h b, x (h * P.ρ (P.cs.simple b)) =
    x h * (X.act₀ h (x (P.ρ (P.cs.simple b))) * r.cancelled point h (P.ρ (P.cs.simple b)))
  d_base : ∀ g, X.d (x (P.j g)) = point⁻¹ * X.act₁ (P.j g) point
  d_simple : ∀ b, X.d (x (P.ρ (P.cs.simple b))) = point⁻¹ * X.act₁ (P.ρ (P.cs.simple b)) point

namespace Input
variable {P r} (t : P.Input r)

abbrev fill := r.common.fill t.x t.point

theorem mul (h k : H) (hk : k ∈ P.generators) :
    t.x (h * k) = t.x h * (X.act₀ h (t.x k) * r.cancelled t.point h k) := by
  rcases hk with ⟨g,rfl⟩ | ⟨b,rfl⟩
  · rw [t.base, r.cancelled_none _ _ _ (P.preserves g), mul_one]
  · exact t.simple h b

theorem one : t.x 1 = 1 := by
  have e := t.base 1 1
  simpa using e.symm

theorem point_law (h : H) : X.d (t.x h) = t.point⁻¹ * X.act₁ h t.point := by
  let f (k : H) := t.point⁻¹ * X.act₁ k t.point
  have hf (k l : H) : f (k * l) = f k * X.act₁ k (f l) := by
    simp only [f, map_mul, MulAut.mul_apply, map_inv]
    group
  let T : Submonoid H :=
    { carrier := {k | ∀ g, X.d (t.x (g * k)) = X.d (t.x g) * X.act₁ g (f k)}
      one_mem' := fun g => by simp [f]
      mul_mem' := by
        intro k l hk hl g
        rw [← mul_assoc, hl, hk, hf, map_mul X.act₁, MulAut.mul_apply,
          map_mul (X.act₁ g) (f k), mul_assoc] }
  have ht : Submonoid.closure P.generators ≤ T := by
    apply Submonoid.closure_le.mpr
    intro k hk g
    have he : X.d (t.x k) = f k := by
      rcases hk with ⟨g,rfl⟩ | ⟨b,rfl⟩
      · exact t.d_base g
      · exact t.d_simple b
    rw [t.mul g k hk, map_mul, map_mul, X.equivariant, he]
    simp [RootSigns.Coordinates.cancelled, map_prod, apply_ite X.d, r.killed]
  have e := ht (show h ∈ Submonoid.closure P.generators by rw [P.generates]; trivial) 1
  simpa [t.one, f] using e

theorem cycle : r.common.full.IsCycle t.fill :=
  r.cycle_of_generators _ P.generates t.x t.point t.regular t.one t.point_law t.mul

end Input
end SignedAction

variable {U V R S F : Type*} [CommGroup U] [CommGroup V] [CommGroup R] [CommGroup S]
  [CommGroup F] {X : TorusComplex H U V} {Y : TorusComplex H R S} {a : H →* MulAut F}
  (P : SignedAction Γ s) (r : s.Coordinates a X) (d : s.Coordinates (1 : H →* MulAut ℂˣ) Y)

/-- Logarithmic pairing and reflection criteria for two inputs using
one action on the roots. -/
structure SignedModel where
  N : Type
  [groupN : CommGroup N]
  [actionH : MulDistribMulAction H N]
  [actionΓ : MulDistribMulAction Γ N]
  A : Type*
  B : Type*
  [groupA : CommGroup A]
  [groupB : CommGroup B]
  L : TorusComplex H A B
  p : L.Map d.common.full
  h₀ : Function.Surjective p.f₀
  h₁ : Function.Surjective p.f₁
  E : TorusLogCup r.common.full p N
  ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ
  base : ∀ g (n : N), P.j g • n = g • n
  trivial : ∀ k (n : N), P.ρ k • n = n
  geom : P.Input r
  dual : P.Input d
  test : ∀ b, ReflectionTest E (P.ρ (P.cs.simple b)) geom.fill dual.fill

attribute [instance] SignedModel.groupN SignedModel.actionH SignedModel.actionΓ
  SignedModel.groupA SignedModel.groupB

namespace SignedModel
variable {P r d} (M : SignedModel P r d)

/-- Both cycles now live on the full common complexes. -/
def model : Model Γ where
  H := H
  N := M.N
  U := U × (I → F)
  V := V × (I → F)
  R := R × (I → ℂˣ)
  S := S × (I → ℂˣ)
  A := M.A
  B := M.B
  X := r.common.full
  Y := d.common.full
  L := M.L
  p := M.p
  h₀ := M.h₀
  h₁ := M.h₁
  E := M.E
  ι := M.ι
  j := P.j
  base := M.base
  K := P.K
  I := P.J
  matrix := P.matrix
  cs := P.cs
  ρ := P.ρ
  α := P.α
  trivial := M.trivial
  simple := P.simple
  x := M.geom.fill
  z := M.dual.fill
  geometric := M.geom.cycle
  parameter := M.dual.cycle
  test := M.test

end SignedModel
end Langlands.Endoscopy.Weighted.WeylCup
