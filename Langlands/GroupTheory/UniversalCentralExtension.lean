import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Universal central extensions of groups

The definitions and the lifting properties follow Steinberg, *Lectures on
Chevalley Groups* (AMS, 2016), Chapter 7, printed pp. 47–49.

## Main definitions

* `Langlands.GroupTheory.IsCentralExtension p`: the homomorphism `p : E →* G` is
  surjective and its kernel is central.
* `Langlands.GroupTheory.IsCentralExtension.toGroupExtension`: the Mathlib
  `GroupExtension p.ker E G` given by the kernel inclusion and `p`.
* `Langlands.GroupTheory.IsUniversalCentralExtension.{v} p`: `p` is a central
  extension projection, and for every central extension projection
  `q : H →* G` with `H : Type v` there is a unique `f : E →* H` with
  `q.comp f = p`.
* `Langlands.GroupTheory.IsUniversalCentralExtension.lift`: the comparison
  homomorphism to a competing central extension.
* `Langlands.GroupTheory.IsUniversalCentralExtension.liftAut`: for universality in
  the universe of `E`, the homomorphism `MulAut G →* MulAut E` sending `σ` to the
  unique automorphism of `E` covering `σ`.
-/

namespace Langlands.GroupTheory

open scoped commutatorElement

universe v u w

variable {E : Type u} {G : Type w} {H : Type v} [Group E] [Group G] [Group H]

/-- A central extension projection is surjective and has central kernel. -/
def IsCentralExtension (p : E →* G) : Prop :=
  Function.Surjective p ∧ p.ker ≤ Subgroup.center E

namespace IsCentralExtension

/-- The short exact sequence associated to a central extension projection. -/
def toGroupExtension {p : E →* G} (hp : IsCentralExtension p) :
    GroupExtension p.ker E G where
  inl := p.ker.subtype
  rightHom := p
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := p.ker.range_subtype
  rightHom_surjective := hp.1

@[simp]
theorem toGroupExtension_inl {p : E →* G} (hp : IsCentralExtension p) :
    hp.toGroupExtension.inl = p.ker.subtype :=
  rfl

@[simp]
theorem toGroupExtension_rightHom {p : E →* G} (hp : IsCentralExtension p) :
    hp.toGroupExtension.rightHom = p :=
  rfl

/-- The kernel of the associated short exact sequence is central. -/
theorem toGroupExtension_range_inl_le_center {p : E →* G} (hp : IsCentralExtension p) :
    hp.toGroupExtension.inl.range ≤ Subgroup.center E := by
  rw [toGroupExtension_inl, Subgroup.range_subtype]
  exact hp.2

/-- The projection of a group extension with central kernel is a central extension
projection. -/
theorem of_groupExtension {N : Type*} [Group N] (S : GroupExtension N E G)
    (hS : S.inl.range ≤ Subgroup.center E) : IsCentralExtension S.rightHom :=
  ⟨S.rightHom_surjective, S.range_inl_eq_ker_rightHom ▸ hS⟩

/-- Transport of the base group preserves the central extension property. -/
theorem postcomp {p : E →* G} (hp : IsCentralExtension p) (e : G ≃* H) :
    IsCentralExtension (e.toMonoidHom.comp p) := by
  refine ⟨e.surjective.comp hp.1, ?_⟩
  rw [MonoidHom.ker_comp_of_injective p e.toMonoidHom e.injective]
  exact hp.2

/-- The commutator of two lifts depends only on their images in the base group. -/
theorem commutatorElement_eq_of_map_eq {q : H →* G} (hq : IsCentralExtension q)
    {a a' b b' : H} (ha : q a = q a') (hb : q b = q b') : ⁅a, b⁆ = ⁅a', b'⁆ := by
  have hcenter {x y : H} (h : q x = q y) : y⁻¹ * x ∈ Subgroup.center H :=
    hq.2 (by simp [MonoidHom.mem_ker, h])
  have ha' : Commute (a'⁻¹ * a) b := (Subgroup.mem_center_iff.mp (hcenter ha) b).symm
  have hb' : Commute a' (b'⁻¹ * b) := Subgroup.mem_center_iff.mp (hcenter hb) a'
  calc
    ⁅a, b⁆ = ⁅a' * (a'⁻¹ * a), b⁆ := by simp
    _ = ⁅a', b⁆ := by rw [commutatorElement_mul_left_eq_conj_mul, ha'.commutator_eq]; simp
    _ = ⁅a', b' * (b'⁻¹ * b)⁆ := by simp
    _ = ⁅a', b'⁆ := by rw [commutatorElement_mul_right_eq_mul_conj, hb'.commutator_eq]; simp

/-- Two homomorphisms from a perfect group over the same map to the base coincide. -/
theorem hom_eq_of_comp_eq [Group.IsPerfect E] {q : H →* G} (hq : IsCentralExtension q)
    {f g : E →* H} (h : q.comp f = q.comp g) : f = g := by
  have hcomm : Set.EqOn f g (commutatorSet E) := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.mp hx
    rw [map_commutatorElement, map_commutatorElement]
    exact hq.commutatorElement_eq_of_map_eq
      (DFunLike.congr_fun h a) (DFunLike.congr_fun h b)
  apply MonoidHom.ext
  intro e
  apply MonoidHom.eqOn_closure hcomm
  rw [← commutator_eq_closure, Group.IsPerfect.commutator_eq_top]
  exact Subgroup.mem_top _

end IsCentralExtension

/-- Universality among central extensions of `G` whose middle groups belong to `Type v`:
`p` is a central extension projection, and for every central extension projection
`q : H →* G` with `H : Type v` there is a unique `f : E →* H` with `q.comp f = p`.
The universe `v` is the first universe parameter, so `IsUniversalCentralExtension.{v} p`
fixes the universe of the competing middle groups. -/
def IsUniversalCentralExtension (p : E →* G) : Prop :=
  IsCentralExtension p ∧
    ∀ (H : Type v) [Group H] (q : H →* G), IsCentralExtension q →
      ∃! f : E →* H, q.comp f = p

namespace IsUniversalCentralExtension

variable {p : E →* G}

/-- A universal central extension projection is a central extension projection. -/
theorem isCentralExtension (h : IsUniversalCentralExtension.{v} p) : IsCentralExtension p :=
  h.1

/-- If `E` is perfect, then `p` is universal for `Type v` as soon as every central extension
projection `q : H →* G` with `H : Type v` admits some `f : E →* H` with `q.comp f = p`. -/
theorem of_exists_lift [Group.IsPerfect E] (hp : IsCentralExtension p)
    (h : ∀ (H : Type v) [Group H] (q : H →* G), IsCentralExtension q →
      ∃ f : E →* H, q.comp f = p) : IsUniversalCentralExtension.{v} p := by
  refine ⟨hp, ?_⟩
  intro H _ q hq
  obtain ⟨f, hf⟩ := h H q hq
  exact ⟨f, hf, fun g hg => hq.hom_eq_of_comp_eq (hg.trans hf.symm)⟩

/-- The homomorphism from the universal central extension to a competing extension. -/
noncomputable def lift (h : IsUniversalCentralExtension.{v} p) (q : H →* G)
    (hq : IsCentralExtension q) : E →* H :=
  Classical.choose (h.2 H q hq)

@[simp]
theorem comp_lift (h : IsUniversalCentralExtension.{v} p) (q : H →* G)
    (hq : IsCentralExtension q) : q.comp (h.lift q hq) = p :=
  (Classical.choose_spec (h.2 H q hq)).1

@[simp]
theorem lift_apply (h : IsUniversalCentralExtension.{v} p) (q : H →* G)
    (hq : IsCentralExtension q) (e : E) : q (h.lift q hq e) = p e :=
  DFunLike.congr_fun (h.comp_lift q hq) e

/-- Every homomorphism over `G` to the competing extension is the universal lift. -/
theorem lift_unique (h : IsUniversalCentralExtension.{v} p) (q : H →* G)
    (hq : IsCentralExtension q) (f : E →* H) (hf : q.comp f = p) : f = h.lift q hq :=
  (Classical.choose_spec (h.2 H q hq)).2 f hf

/-- Two homomorphisms over `G` to a competing extension coincide. -/
theorem hom_ext (h : IsUniversalCentralExtension.{v} p) {q : H →* G}
    (hq : IsCentralExtension q) {f g : E →* H} (hf : q.comp f = p) (hg : q.comp g = p) :
    f = g :=
  (h.lift_unique q hq f hf).trans (h.lift_unique q hq g hg).symm

/-- The universal lift of the projection itself is the identity. -/
@[simp]
theorem lift_self (h : IsUniversalCentralExtension.{u} p) :
    h.lift p h.isCentralExtension = MonoidHom.id E :=
  (h.lift_unique p h.isCentralExtension (MonoidHom.id E) rfl).symm

private noncomputable def liftAutHom (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) :
    E →* E :=
  h.lift (σ.symm.toMonoidHom.comp p) (h.isCentralExtension.postcomp σ.symm)

private theorem project_liftAutHom (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G)
    (e : E) : p (liftAutHom h σ e) = σ (p e) := by
  apply σ.symm.injective
  rw [σ.symm_apply_apply]
  exact DFunLike.congr_fun (h.comp_lift _ (h.isCentralExtension.postcomp σ.symm)) e

private theorem liftAutHom_unique (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G)
    (f : E →* E) (hf : ∀ e, p (f e) = σ (p e)) : f = liftAutHom h σ := by
  have hcomp : (σ.symm.toMonoidHom.comp p).comp f = p :=
    MonoidHom.ext fun e => by
      change σ.symm (p (f e)) = p e
      rw [hf, σ.symm_apply_apply]
  exact h.lift_unique _ (h.isCentralExtension.postcomp σ.symm) f hcomp

private theorem liftAutHom_leftInverse (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) :
    Function.LeftInverse (liftAutHom h σ.symm) (liftAutHom h σ) := by
  let f := (liftAutHom h σ.symm).comp (liftAutHom h σ)
  have hf : p.comp f = p := MonoidHom.ext fun e => by
    change p (liftAutHom h σ.symm (liftAutHom h σ e)) = p e
    rw [project_liftAutHom, project_liftAutHom, σ.symm_apply_apply]
  exact DFunLike.congr_fun (h.hom_ext h.isCentralExtension hf (MonoidHom.comp_id p))

private noncomputable def liftAutEquiv (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) :
    MulAut E where
  toFun := liftAutHom h σ
  invFun := liftAutHom h σ.symm
  left_inv := liftAutHom_leftInverse h σ
  right_inv := liftAutHom_leftInverse h σ.symm
  map_mul' := map_mul _

private theorem liftAutEquiv_unique (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G)
    (τ : MulAut E) (hτ : ∀ e, p (τ e) = σ (p e)) : τ = liftAutEquiv h σ :=
  MulEquiv.ext fun e => DFunLike.congr_fun (liftAutHom_unique h σ τ.toMonoidHom hτ) e

/-- The unique lifts of base automorphisms form a homomorphism of automorphism groups. -/
noncomputable def liftAut (h : IsUniversalCentralExtension.{u} p) : MulAut G →* MulAut E where
  toFun := liftAutEquiv h
  map_one' := (liftAutEquiv_unique h 1 1 fun _ => rfl).symm
  map_mul' σ τ := (liftAutEquiv_unique h (σ * τ) (liftAutEquiv h σ * liftAutEquiv h τ)
    fun e => by
      change p (liftAutHom h σ (liftAutHom h τ e)) = σ (τ (p e))
      rw [project_liftAutHom, project_liftAutHom]).symm

/-- The lift of `σ` covers `σ`. -/
@[simp]
theorem project_liftAut (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) (e : E) :
    p (h.liftAut σ e) = σ (p e) :=
  project_liftAutHom h σ e

/-- The commuting square of the lift of `σ`, as an equality of homomorphisms. -/
theorem comp_liftAut (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) :
    p.comp (h.liftAut σ).toMonoidHom = σ.toMonoidHom.comp p :=
  MonoidHom.ext (h.project_liftAut σ)

/-- An endomorphism of the extension covering `σ` is the lift of `σ`. -/
theorem hom_eq_liftAut (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) (f : E →* E)
    (hf : ∀ e, p (f e) = σ (p e)) : f = (h.liftAut σ).toMonoidHom :=
  MonoidHom.ext fun e => DFunLike.congr_fun (liftAutHom_unique h σ f hf) e

/-- A commuting automorphism of the extension is determined by its base automorphism. -/
theorem liftAut_unique (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) (τ : MulAut E)
    (hτ : ∀ e, p (τ e) = σ (p e)) : τ = h.liftAut σ :=
  liftAutEquiv_unique h σ τ hτ

/-- An automorphism of the extension is the lift of `σ` exactly when it covers `σ`. -/
theorem eq_liftAut_iff (h : IsUniversalCentralExtension.{u} p) (σ : MulAut G) (τ : MulAut E) :
    τ = h.liftAut σ ↔ ∀ e, p (τ e) = σ (p e) :=
  ⟨fun hτ e => hτ ▸ h.project_liftAut σ e, h.liftAut_unique σ τ⟩

end IsUniversalCentralExtension

end Langlands.GroupTheory
