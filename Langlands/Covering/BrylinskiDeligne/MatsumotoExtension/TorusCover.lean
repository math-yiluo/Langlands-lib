import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.MatrixTits
import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.RankOneLift

/-!
# Central extensions of the torus with Weyl operators

A `TorusCover` is the input of Matsumoto's construction in §§6–7: a central extension `H` of
the group of characters `Hom(X, Kˣ)` (the rational points of the split torus) by `A`,
together with

* for every simple root `α`, lifts `h̃_α(u)` of the coroot elements `h_α(u)` whose products
  are governed by a Steinberg cocycle `c_α`;
* for every simple root `α`, an automorphism `θ_α` of `H` with `θ_α(z) = h̃_α(α(z)⁻¹) z`; its
  projection is `z̄ ↦ h_α(α(z̄)⁻¹) z̄` (`proj_refl`), the reflection `s_α` of the torus, which is
  conjugation by `n_α`;
* the commutation rule `z h̃_α(v) z⁻¹ = h̃_α(α(z)⁻¹)⁻¹ h̃_α(v α(z)⁻¹)`;
* the braid relations among the `θ_α`, so that reduced words define `θ_σ` for every Weyl
  element `σ`;
* the torus part of Matsumoto's Lemma 7.2(b) (printed p. 45), stated for the operators `θ_σ`:
  `θ_σ(h̃_β(u)) = h̃_α(u)` when `σ β = α` for simple `α, β`.

This file derives further identities of the torus used in the commutation of the left and
right operators (the analogue of Matsumoto's Lemma 7.2): the projection formula `proj_refl`,
`θ_α(h̃_α(u)) = h̃_α(u⁻¹)`, `θ_α² = Ad(h̃_α(-1))`, and the identities for the operators `θ_σ`
of reduced words (`theta_simple_mul`, `theta_mul_simple`, `theta_lift`, `theta_lift_opp`). The
compatibility of `θ_σ` with conjugation by Tits's section `n(σ)` on the projection,
`TorusCover.torusHom_proj_theta_mul_nsec`, is proved in the module `CoverSpace`.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v w

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}

/-- The value of a character of `X` at a root. -/
def rootValue (P : RootDatum J X Y) {K : Type u} [Field K] (i : J)
    (χ : Multiplicative X →* Kˣ) : Kˣ :=
  χ (Multiplicative.ofAdd (P.root i))

theorem rootValue_mul {K : Type u} [Field K] (i : J) (χ ψ : Multiplicative X →* Kˣ) :
    rootValue P i (χ * ψ) = rootValue P i χ * rootValue P i ψ := rfl

theorem rootValue_one {K : Type u} [Field K] (i : J) :
    rootValue P i (1 : Multiplicative X →* Kˣ) = 1 := rfl

theorem rootValue_inv {K : Type u} [Field K] (i : J) (χ : Multiplicative X →* Kˣ) :
    rootValue P i χ⁻¹ = (rootValue P i χ)⁻¹ := rfl

theorem rootValue_corootChar {K : Type u} [Field K] (i j : J) (u : Kˣ) :
    rootValue P i (ChevalleyData.corootChar (P := P) j u) = u ^ P.pairing i j := by
  simp [rootValue, ChevalleyData.corootChar, root_coroot_eq_pairing]

theorem rootValue_corootChar_self {K : Type u} [Field K] (i : J) (u : Kˣ) :
    rootValue P i (ChevalleyData.corootChar (P := P) i u) = u ^ 2 := by
  rw [rootValue_corootChar, pairing_same]
  norm_num

variable (b) (K : Type u) [Field K] (A : Type v) [CommGroup A] [Finite J] [P.IsReduced]

/-- A central extension of the split torus by `A` with Weyl operators
`refl i z = h̃_i(α_i(z̄)⁻¹) z`, which play the role of the inverses of Matsumoto's operators
`θ_α` (Lemma 6.5(a), printed p. 38), with the correction factor on the left. -/
structure TorusCover where
  /-- The extension group. -/
  H : Type w
  [instGroup : Group H]
  /-- The inclusion of the coefficients. -/
  incl : A →* H
  incl_injective : Function.Injective incl
  incl_comm : ∀ a z, incl a * z = z * incl a
  /-- The projection to the characters of `X`, that is, to the rational points of the torus. -/
  proj : H →* (Multiplicative X →* Kˣ)
  proj_surjective : Function.Surjective proj
  proj_eq_one_iff : ∀ z, proj z = 1 ↔ z ∈ incl.range
  /-- The lifts `h̃_α(u)` of the coroot elements of the simple roots. -/
  lift : b.support → Kˣ → H
  proj_lift : ∀ i u, proj (lift i u) = ChevalleyData.corootChar (P := P) (i : J) u
  /-- The Steinberg cocycle of the lifts of a simple root. -/
  cocycle : b.support → SteinbergCocycle K A
  lift_mul : ∀ i u v, lift i u * lift i v = incl (cocycle i u v) * lift i (u * v)
  lift_comm : ∀ i z v, z * lift i v * z⁻¹ =
    (lift i (rootValue P (i : J) (proj z))⁻¹)⁻¹ * lift i (v * (rootValue P (i : J) (proj z))⁻¹)
  /-- The Weyl operators of the simple roots. -/
  refl : b.support → MulAut H
  refl_apply : ∀ i z, refl i z = lift i (rootValue P (i : J) (proj z))⁻¹ * z
  braid : Langlands.Group.SatisfiesBraidRelations (wsimple b) refl
  /-- The torus part of Matsumoto's Lemma 7.2(b), stated for the operators `θ_σ`:
  `θ_σ(h̃_j(u)) = h̃_i(u)` when `σ j = i`. -/
  braidSection_lift : ∀ (σ : weylPerms b) (i j : b.support), (σ : Equiv.Perm J) (j : J) = i →
    ∀ u, braidSection b refl σ (lift j u) = lift i u

attribute [instance] TorusCover.instGroup

namespace TorusCover

variable {b K A}
variable (T : TorusCover.{u, v, w} b K A)

/-- The Weyl operator `θ_σ` of a Weyl element, evaluated along a reduced word. -/
def theta (σ : weylPerms b) : MulAut T.H := braidSection b T.refl σ

/-- The lift of `h_α(-1)`. -/
def tl (i : b.support) : T.H := T.lift i (-1)

theorem lift_one (i : b.support) : T.lift i 1 = 1 :=
  MatsumotoExtension.lift_one (T.cocycle i) T.incl (T.lift i) (T.lift_mul i)

theorem incl_mem_center (a : A) (z : T.H) : T.incl a * z * (T.incl a)⁻¹ = z := by
  rw [T.incl_comm, mul_inv_cancel_right]

theorem proj_incl (a : A) : T.proj (T.incl a) = 1 :=
  (T.proj_eq_one_iff _).2 ⟨a, rfl⟩

theorem refl_incl (i : b.support) (a : A) : T.refl i (T.incl a) = T.incl a := by
  rw [T.refl_apply, T.proj_incl, rootValue_one, inv_one, T.lift_one, one_mul]

theorem proj_refl (i : b.support) (z : T.H) :
    T.proj (T.refl i z) =
      ChevalleyData.corootChar (P := P) (i : J) (rootValue P (i : J) (T.proj z))⁻¹ * T.proj z := by
  rw [T.refl_apply, map_mul, T.proj_lift]

theorem rootValue_proj_refl (i : b.support) (z : T.H) :
    rootValue P (i : J) (T.proj (T.refl i z)) = (rootValue P (i : J) (T.proj z))⁻¹ := by
  rw [T.proj_refl, rootValue_mul, rootValue_corootChar_self]
  group

/-- `θ_α(h̃_α(u)) = h̃_α(u⁻¹)`. -/
theorem refl_lift_self (i : b.support) (u : Kˣ) : T.refl i (T.lift i u) = T.lift i u⁻¹ := by
  rw [T.refl_apply, T.proj_lift, rootValue_corootChar_self, T.lift_mul,
    cocycle_inv_sq_self, map_one, one_mul]
  congr 1
  group

theorem lift_inv (i : b.support) (u : Kˣ) :
    (T.lift i u)⁻¹ = (T.incl (T.cocycle i u u⁻¹))⁻¹ * T.lift i u⁻¹ := by
  have h := liftCoord_inv (T.cocycle i) T.incl T.incl_comm (T.lift i) (T.lift_mul i) 1 u
  simpa [liftCoord] using h

/-- Conjugation by `z` on the lifts, solved for the product `z h̃_α(v)`. -/
theorem mul_lift (i : b.support) (z : T.H) (v : Kˣ) :
    z * T.lift i v = (T.lift i (rootValue P (i : J) (T.proj z))⁻¹)⁻¹ *
      T.lift i (v * (rootValue P (i : J) (T.proj z))⁻¹) * z := by
  rw [← T.lift_comm, inv_mul_cancel_right]

/-- Moving `z` to the right of a lift. -/
theorem lift_mul_mul_lift (i : b.support) (u v : Kˣ) (z : T.H) :
    T.lift i u * z * T.lift i v = T.lift i u * (T.lift i (rootValue P (i : J) (T.proj z))⁻¹)⁻¹ *
      T.lift i (v * (rootValue P (i : J) (T.proj z))⁻¹) * z := by
  rw [mul_assoc, T.mul_lift]; group

/-- `θ_α(z) h̃_α(v) = h̃_α(v α(z)⁻¹) z`. -/
theorem refl_mul_lift (i : b.support) (z : T.H) (v : Kˣ) :
    T.refl i z * T.lift i v = T.lift i (v * (rootValue P (i : J) (T.proj z))⁻¹) * z := by
  rw [T.refl_apply, mul_assoc, T.mul_lift, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- `θ_α² = Ad(h̃_α(-1))`. -/
theorem refl_refl (i : b.support) (z : T.H) :
    T.refl i (T.refl i z) = T.tl i * z * (T.tl i)⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m, rootValue P (i : J) (T.proj z) = m := ⟨_, rfl⟩
  have hm' : rootValue P (i : J) (T.proj (T.refl i z)) = m⁻¹ := by
    rw [T.rootValue_proj_refl, hm]
  rw [T.refl_apply (z := T.refl i z), hm', inv_inv, T.refl_apply, hm, ← mul_assoc, T.lift_mul,
    mul_inv_cancel, T.lift_one, mul_one, eq_mul_inv_iff_mul_eq, mul_assoc, tl, T.mul_lift, hm,
    ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [lift_eq_liftCoord T.incl (T.lift i), liftCoord_inv (T.cocycle i) T.incl T.incl_comm
    (T.lift i) (T.lift_mul i), liftCoord_mul (T.cocycle i) T.incl T.incl_comm (T.lift i)
    (T.lift_mul i), incl_mul_liftCoord]
  congr 1
  · simp only [inv_inv, one_mul, inv_one, mul_one]
    rw [(T.cocycle i).neg_mul_right m (-1 * m⁻¹), show -(m * (-1 * m⁻¹)) = 1 by unit_eq,
      (T.cocycle i).one_right, mul_one, (T.cocycle i).inv_inv m⁻¹ m, inv_inv, mul_inv_cancel]
  · unit_eq

theorem list_prod_refl_incl (l : List b.support) (a : A) :
    ((l.map T.refl).prod : MulAut T.H) (T.incl a) = T.incl a := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.prod_cons, MulAut.mul_apply, ih, T.refl_incl]

theorem theta_incl (σ : weylPerms b) (a : A) : T.theta σ (T.incl a) = T.incl a :=
  T.list_prod_refl_incl _ a

theorem theta_lift (σ : weylPerms b) {i j : b.support} (h : (σ : Equiv.Perm J) (j : J) = i)
    (u : Kˣ) : T.theta σ (T.lift j u) = T.lift i u :=
  T.braidSection_lift σ i j h u

section Theta

variable [Module.IsTorsionFree ℤ X]

theorem theta_one : T.theta 1 = 1 := braidSection_one b T.braid

theorem theta_simple_mul (σ : weylPerms b) (i : b.support)
    (h : b.IsPos ((σ : Equiv.Perm J)⁻¹ i)) :
    T.theta (wsimple b i * σ) = T.refl i * T.theta σ :=
  braidSection_simple_mul b T.braid σ i h

theorem theta_mul_simple (σ : weylPerms b) (i : b.support) (h : b.IsPos ((σ : Equiv.Perm J) i)) :
    T.theta (σ * wsimple b i) = T.theta σ * T.refl i :=
  braidSection_mul_simple b T.braid σ i h

/-- The analogue of the torus part of Lemma 7.2(b) when the image of the simple root `β` is the
opposite of the simple root `α`: then `θ_σ(h̃_β(u)) = h̃_α(u⁻¹)`. -/
theorem theta_lift_opp (σ : weylPerms b) {α β : b.support}
    (h : (σ : Equiv.Perm J) (β : J) = P.reflectionPerm α α) (u : Kˣ) :
    T.theta σ (T.lift β u) = T.lift α u⁻¹ := by
  set τ := σ * wsimple b β with hτ
  have hτβ : (τ : Equiv.Perm J) β = α := by
    change (σ : Equiv.Perm J) (P.reflectionPerm β β) = α
    rw [weylPerm_opp, h, opp_opp]
  have hσ : τ * wsimple b β = σ := by
    rw [hτ, mul_assoc, wsimple_mul_self, mul_one]
  have hpos : b.IsPos ((τ : Equiv.Perm J) β) := hτβ ▸ RootPairing.Base.isPos_of_mem_support α.2
  rw [← hσ, T.theta_mul_simple τ β hpos, MulAut.mul_apply, T.refl_lift_self, T.theta_lift τ hτβ]

end Theta

end TorusCover

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
