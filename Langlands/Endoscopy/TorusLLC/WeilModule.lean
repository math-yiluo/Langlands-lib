import Langlands.Cohomology.Tate.ZeroDefinitions

/-! # The module of a Weil extension and its universal crossed homomorphism -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open scoped Classical
open Tate

universe u

/-- Data of a finite quotient with an equivariant abelian quotient of its kernel.
The chosen section is normalized at the identity. -/
structure WeilPresentation (W G A : Type u) [Group W] [Group G] [CommGroup A] where
  π : W →* G
  s : G → W
  proj (g : G) : π (s g) = g
  unit : s 1 = 1
  q : π.ker →* A
  onto : Function.Surjective q
  conj : W → A →* A
  equivariant (w : W) (k : π.ker) :
    q ⟨w * k.val * w⁻¹, by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp k.property]⟩ =
      conj w (q k)

namespace WeilPresentation

variable {W G A : Type u} [Group W] [Group G] [CommGroup A] [Fintype G]

/-- The augmentation subgroup in function coordinates. -/
def aug (G : Type u) [Fintype G] : AddSubgroup (G → ℤ) where
  carrier := {d | ∑ g, d g = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ g, x g = 0 at hx
    change ∑ g, y g = 0 at hy
    simp [Finset.sum_add_distrib, hx, hy]
  neg_mem' := by
    intro x hx
    change ∑ g, x g = 0 at hx
    simp [Finset.sum_neg_distrib, hx]

/-- The difference of the basis vectors at `g` and `1`. -/
def delta (g : G) : aug G :=
  ⟨Pi.single g 1 - Pi.single 1 1, by
    change ∑ i : G, (Pi.single g 1 - Pi.single 1 1 : G → ℤ) i = 0
    simp [Pi.single_apply, Finset.sum_sub_distrib]⟩

@[simp] theorem delta_one : delta (1 : G) = 0 := Subtype.ext (sub_self _)

theorem sum_delta (d : aug G) : ∑ g, d.val g • delta g = d := by
  have hd : ∑ g, d.val g = 0 := d.property
  apply Subtype.ext
  change (aug G).subtype (∑ g, d.val g • delta g) = d.val
  rw [map_sum]
  simp only [map_zsmul, AddSubgroup.subtype_apply, delta, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hd, zero_smul, sub_zero]
  funext i
  simp [Finset.sum_apply, Pi.single_apply, apply_ite]

/-- Additive coordinates before equipping the extension with its twisted action. -/
abbrev Space (G A : Type u) [Fintype G] [CommGroup A] := Additive A × aug G

variable (P : WeilPresentation W G A)

/-- The kernel coordinate of a Weil element in the chosen section. -/
def rem (w : W) : P.π.ker :=
  ⟨w * (P.s (P.π w))⁻¹, by simp [MonoidHom.mem_ker, P.proj]⟩

/-- Universal crossed homomorphism in section coordinates. -/
def u (w : W) : Space G A := (Additive.ofMul (P.q (P.rem w)), delta (P.π w))

@[simp] theorem u_s (g : G) : P.u (P.s g) = (0, delta g) := by
  have h : P.rem (P.s g) = 1 := Subtype.ext (by simp [rem, P.proj])
  simp [u, h, P.proj]

@[simp] theorem u_one : P.u 1 = 0 := by
  change P.u 1 = (0, 0)
  simpa [P.unit] using P.u_s 1

@[simp] theorem u_ker (k : P.π.ker) : P.u k.val = (Additive.ofMul (P.q k), 0) := by
  have h : P.rem k.val = k := Subtype.ext (by simp [rem, MonoidHom.mem_ker.mp k.property, P.unit])
  simp [u, h, MonoidHom.mem_ker.mp k.property]

theorem u_mul_ker (k : P.π.ker) (w : W) : P.u (k.val * w) = P.u k.val + P.u w := by
  have h : P.rem (k.val * w) = k * P.rem w := Subtype.ext (by
    simp [rem, MonoidHom.mem_ker.mp k.property, mul_assoc])
  rw [P.u_ker]
  simp [u, h, MonoidHom.mem_ker.mp k.property]

theorem u_decompose (b : Space G A) :
    ∃ k : P.π.ker, b = P.u k.val + ∑ g, b.2.val g • P.u (P.s g) := by
  obtain ⟨k, hk⟩ := P.onto b.1.toMul
  refine ⟨k, ?_⟩
  apply Prod.ext
  · simp [P.u_ker, hk, Prod.fst_sum]
  · simp [P.u_ker, Prod.snd_sum, sum_delta]

variable {C : Type*} [AddCommGroup C]

theorem hom_ext {f g : Space G A →+ C} (h : ∀ w, f (P.u w) = g (P.u w)) : f = g := by
  ext b
  obtain ⟨k, hk⟩ := P.u_decompose b
  rw [hk, map_add, map_add, map_sum, map_sum]
  simp only [map_zsmul, h]

/-- Extend values on the kernel and on the section by additivity. -/
def lift (β : Additive A →+ C) (f : W → C) : Space G A →+ C where
  toFun b := β b.1 + ∑ g, b.2.val g • f (P.s g)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Pi.add_apply, map_add,
      add_smul, Finset.sum_add_distrib]
    abel

theorem lift_u (β : Additive A →+ C) (f : W → C) (h1 : f 1 = 0)
    (hk : ∀ (k : P.π.ker) w, f (k.val * w) = β (Additive.ofMul (P.q k)) + f w) (w : W) :
    P.lift β f (P.u w) = f w := by
  have he : f w = β (Additive.ofMul (P.q (P.rem w))) + f (P.s (P.π w)) := by
    simpa only [rem, inv_mul_cancel_right] using hk (P.rem w) (P.s (P.π w))
  rw [he]
  simp [lift, u, delta, Pi.single_apply, sub_smul, Finset.sum_sub_distrib, ite_smul, P.unit, h1]

/-- Translation by a Weil element on the extension module. -/
def translate (w : W) : Space G A →+ Space G A :=
  P.lift ((P.conj w).toAdditive.prod 0) (fun v => P.u (w * v) - P.u w)

theorem translate_u (w v : W) : P.translate w (P.u v) = P.u (w * v) - P.u w := by
  apply P.lift_u _ _ (by simp) _ v
  intro k t
  let l : P.π.ker := ⟨w * k.val * w⁻¹, by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp k.property]⟩
  have he : w * (k.val * t) = l.val * (w * t) := by simp [l, mul_assoc]
  rw [he, P.u_mul_ker, P.u_ker, add_sub_assoc]
  change (Additive.ofMul (P.q l), 0) + _ = (Additive.ofMul (P.conj w (P.q k)), 0) + _
  rw [show P.q l = _ from P.equivariant w k]

theorem translate_eq (w : W) : P.translate (P.s (P.π w)) = P.translate w := by
  apply P.hom_ext
  intro v
  rw [translate_u, translate_u]
  have h : P.u (w * v) = P.u (P.rem w).val + P.u (P.s (P.π w) * v) := by
    rw [← P.u_mul_ker]
    simp [rem, mul_assoc]
  have h' : P.u w = P.u (P.rem w).val + P.u (P.s (P.π w)) := by
    rw [← P.u_mul_ker]
    simp [rem]
  rw [h, h']
  abel

/-- The finite quotient acts on the extension by translation. -/
def action : Representation IntegralScalar.{u} G (Space G A) where
  toFun g :=
    { toFun := P.translate (P.s g)
      map_add' := map_add (P.translate (P.s g))
      map_smul' := fun r b => map_zsmul (P.translate (P.s g)) r.down b }
  map_one' := by
    apply LinearMap.toAddMonoidHom_injective
    apply P.hom_ext
    intro w
    change P.translate (P.s 1) (P.u w) = P.u w
    simp [P.unit, translate_u]
  map_mul' g h := by
    apply LinearMap.toAddMonoidHom_injective
    apply P.hom_ext
    intro w
    change P.translate (P.s (g * h)) (P.u w) = P.translate (P.s g) (P.translate (P.s h) (P.u w))
    have he := P.translate_eq (P.s g * P.s h)
    rw [map_mul, P.proj, P.proj] at he
    rw [he, translate_u, translate_u, map_sub, translate_u, translate_u, mul_assoc]
    abel

theorem crossed (w v : W) : P.u (w * v) = P.u w + P.action (P.π w) (P.u v) := by
  change P.u (w * v) = P.u w + P.translate (P.s (P.π w)) (P.u v)
  rw [P.translate_eq, P.translate_u]
  abel

theorem action_inl (w : W) (a : A) :
    P.action (P.π w) (Additive.ofMul a, 0) = (Additive.ofMul (P.conj w a), 0) := by
  change P.translate (P.s (P.π w)) _ = _
  rw [P.translate_eq]
  simp [translate, lift]

/-- A coordinate of the augmentation component. -/
def coeff (A : Type u) [CommGroup A] (g : G) : Space G A →+ ℤ where
  toFun b := b.2.val g
  map_zero' := rfl
  map_add' _ _ := rfl

theorem action_snd (g : G) (b : Space G A) (i : G) :
    (P.action g b).2.val i = b.2.val (g⁻¹ * i) := by
  have he : (coeff A i).comp (P.action g).toAddMonoidHom = coeff A (g⁻¹ * i) := by
    apply P.hom_ext
    intro v
    change (P.translate (P.s g) (P.u v)).2.val i = (P.u v).2.val (g⁻¹ * i)
    rw [P.translate_u]
    simp [u, delta, P.proj, Pi.single_apply, inv_mul_eq_iff_eq_mul]
  exact DFunLike.congr_fun he b

/-- The integral representation of the finite quotient attached to the Weil presentation. -/
def moduleRep : Rep.{u} IntegralScalar.{u} G := Rep.of P.action

end WeilPresentation
end Langlands.Endoscopy.TorusLLC
