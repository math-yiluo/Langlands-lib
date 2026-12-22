import Langlands.GroupScheme.FixedWeil

/-! # Induction for equivariant characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.GroupScheme.FixedWeil.Induction

variable {X : Type*} [AddCommGroup X]

/-- Homomorphisms from the character group that intertwine the action on the
lattice with the given action on the values. -/
def fixedHoms {K : Type*} [Group K] (σ : K →* (X ≃ₗ[ℤ] X)) {N : Type*} [CommGroup N]
    (b : K → (N →* N)) : Subgroup (Multiplicative X →* N) where
  carrier := {χ | ∀ k x, χ (.ofAdd (σ k x)) = b k (χ (.ofAdd x))}
  one_mem' := by intro k x; simp
  mul_mem' := by
    intro χ ψ hχ hψ k x
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul, hχ k x, hψ k x]
  inv_mem' := by
    intro χ hχ k x
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, map_inv, hχ k x]

theorem mem_fixedHoms {K : Type*} [Group K] {σ : K →* (X ≃ₗ[ℤ] X)} {N : Type*} [CommGroup N]
    {b : K → (N →* N)} {χ : Multiplicative X →* N} :
    χ ∈ fixedHoms σ b ↔ ∀ k x, χ (.ofAdd (σ k x)) = b k (χ (.ofAdd x)) := Iff.rfl

variable {G H : Type*} [Group G] [Group H] (ι : H →* G) (τ : G →* (X ≃ₗ[ℤ] X))
  {M M' : Type*} [CommGroup M] [CommGroup M']
  (a : G → (M →* M)) (a' : H → (M' →* M')) (p : M →* M')

/-- `M` is induced from `M'` along `ι`: evaluating translates at the base point
identifies it with the group of `H`-equivariant functions on `G` with values
in `M'`. -/
def IsInduced : Prop :=
  ∀ f : G → M', (∀ (g : G) (h : H), f (g * ι h) = a' h⁻¹ (f g)) →
    ∃! m : M, ∀ g : G, p (a g⁻¹ m) = f g

variable {ι τ a a' p}

/-- Restriction of equivariant characters along an equivariant map. -/
def restrict (hp : ∀ (h : H) (m : M), p (a (ι h) m) = a' h (p m)) :
    fixedHoms τ a →* fixedHoms (τ.comp ι) a' where
  toFun χ := ⟨p.comp χ.1, fun h x => by
    change p (χ.1 (.ofAdd (τ (ι h) x))) = a' h (p (χ.1 (.ofAdd x)))
    rw [χ.2 (ι h) x, hp]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem restrict_apply (hp : ∀ (h : H) (m : M), p (a (ι h) m) = a' h (p m))
    (χ : fixedHoms τ a) (x : Multiplicative X) : (restrict hp χ).1 x = p (χ.1 x) := rfl

variable (ha : ∀ (g g' : G) (m : M), a (g * g') m = a g (a g' m)) (ha1 : ∀ m : M, a 1 m = m)

private theorem translate (χ : fixedHoms τ a) (g : G) (x : X) :
    a g⁻¹ (χ.1 (.ofAdd x)) = χ.1 (.ofAdd (τ g⁻¹ x)) := (χ.2 g⁻¹ x).symm

include ha ha1 in
/-- **Frobenius reciprocity for equivariant characters.** Restriction from
`G`-equivariant characters of an induced group to `H`-equivariant characters
of the inducing group is bijective. -/
theorem restrict_bijective (hp : ∀ (h : H) (m : M), p (a (ι h) m) = a' h (p m))
    (hi : IsInduced ι a a' p) : Function.Bijective (restrict (τ := τ) hp) := by
  -- the functions attached to an `H`-equivariant character
  have heq (χ' : fixedHoms (τ.comp ι) a') (x : X) (g : G) (h : H) :
      χ'.1 (.ofAdd (τ (g * ι h)⁻¹ x)) = a' h⁻¹ (χ'.1 (.ofAdd (τ g⁻¹ x))) := by
    rw [mul_inv_rev, ← map_inv ι h, map_mul, LinearEquiv.mul_apply]
    exact χ'.2 h⁻¹ (τ g⁻¹ x)
  constructor
  · intro χ ψ hχψ
    apply Subtype.ext
    apply MonoidHom.ext
    intro x'
    obtain ⟨x, rfl⟩ : ∃ x : X, Multiplicative.ofAdd x = x' := ⟨x'.toAdd, rfl⟩
    have hv (y : X) : p (χ.1 (.ofAdd y)) = p (ψ.1 (.ofAdd y)) :=
      congrArg (fun φ : fixedHoms (τ.comp ι) a' => φ.1 (.ofAdd y)) hχψ
    obtain ⟨m, -, hm⟩ := hi (fun g => p (χ.1 (.ofAdd (τ g⁻¹ x))))
      (fun g h => heq (restrict hp χ) x g h)
    have h1 := hm (χ.1 (.ofAdd x)) fun g => by rw [translate χ g x]
    have h2 := hm (ψ.1 (.ofAdd x)) fun g => by rw [translate ψ g x, ← hv]
    exact h1.trans h2.symm
  · intro χ'
    choose m hm hu using fun x : X =>
      hi (fun g => χ'.1 (.ofAdd (τ g⁻¹ x))) (fun g h => heq χ' x g h)
    have hm' : ∀ (x : X) (g : G), p (a g⁻¹ (m x)) = χ'.1 (.ofAdd (τ g⁻¹ x)) := hm
    have hadd (x y : X) : m (x + y) = m x * m y := by
      refine (hu (x + y) (m x * m y) fun g => ?_).symm
      rw [map_mul, map_mul, hm' x, hm' y, map_add, ofAdd_add, map_mul]
    let χ : Multiplicative X →* M :=
      { toFun := fun x => m x.toAdd
        map_one' := by
          have h := hadd 0 0
          rw [add_zero] at h
          exact (mul_eq_left.mp h.symm)
        map_mul' := fun x y => hadd x.toAdd y.toAdd }
    have hχ : χ ∈ fixedHoms τ a := by
      intro k x
      change m (τ k x) = a k (m x)
      refine (hu (τ k x) (a k (m x)) fun g => ?_).symm
      have h := hm' x (k⁻¹ * g)
      rw [mul_inv_rev, inv_inv] at h
      rw [← ha, h, map_mul, LinearEquiv.mul_apply]
    refine ⟨⟨χ, hχ⟩, ?_⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    change p (m x.toAdd) = χ'.1 x
    have h := hm' x.toAdd 1
    rw [inv_one, ha1, map_one] at h
    exact h

include ha in
/-- A group is induced as soon as evaluation at finitely or infinitely many
translates `s i` identifies it with a product of copies of `M'`, provided every
element of `G` is some `s i` times an element of the image of `ι`. -/
theorem isInduced_of_section (hp : ∀ (h : H) (m : M), p (a (ι h) m) = a' h (p m))
    {I : Type*} (s : I → G) (hs : ∀ g : G, ∃ (i : I) (h : H), g = s i * ι h)
    (hb : Function.Bijective fun (m : M) (i : I) => p (a (s i)⁻¹ m)) :
    IsInduced ι a a' p := by
  intro f hf
  obtain ⟨m, hm⟩ := hb.2 fun i => f (s i)
  refine ⟨m, fun g => ?_, fun m' hm' => hb.1 ?_⟩
  · obtain ⟨i, h, rfl⟩ := hs g
    rw [mul_inv_rev, ← map_inv ι h, ha, hp, hf]
    exact congrArg (a' h⁻¹) (congrFun hm i)
  · funext i
    exact (hm' (s i)).trans (congrFun hm i).symm

end Langlands.GroupScheme.FixedWeil.Induction
