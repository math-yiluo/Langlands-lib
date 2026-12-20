import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # The finite normalizer group of a presentation (AGIKMS §1.10, p. 30) -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical

universe u v w i g r o

namespace PacketTable.Presentation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.Presentation x)

namespace Weyl
variable {p}

@[ext] theorem ext {a b : p.Weyl} (hf : a.flip = b.flip) (hp : a.perm = b.perm) : a = b := by
  cases a; cases b; cases hf; cases hp; rfl

/-- The element `(f, σ)` stands for `u^f σ̇`, where `σ̇` carries the block in position `j`
to position `σ j`, so that `σ̇ u_j σ̇⁻¹ = u_{σ j}`. -/
instance : Mul p.Weyl :=
  ⟨fun a b => ⟨a.flip + b.flip ∘ ⇑a.perm⁻¹, a.perm * b.perm, fun j => by
    rw [Equiv.Perm.mul_apply, a.preserves, b.preserves]⟩⟩

instance : One p.Weyl := ⟨⟨0, 1, fun _ => rfl⟩⟩

instance : Inv p.Weyl :=
  ⟨fun a => ⟨-(a.flip ∘ ⇑a.perm), a.perm⁻¹, fun j => by
    have h := a.preserves (a.perm⁻¹ j)
    rw [show a.perm (a.perm⁻¹ j) = j by simp] at h
    exact h.symm⟩⟩

@[simp] theorem mul_flip (a b : p.Weyl) : (a * b).flip = a.flip + b.flip ∘ ⇑a.perm⁻¹ := rfl
@[simp] theorem mul_perm (a b : p.Weyl) : (a * b).perm = a.perm * b.perm := rfl
@[simp] theorem one_flip : (1 : p.Weyl).flip = 0 := rfl
@[simp] theorem one_perm : (1 : p.Weyl).perm = 1 := rfl
@[simp] theorem inv_flip (a : p.Weyl) : a⁻¹.flip = -(a.flip ∘ ⇑a.perm) := rfl
@[simp] theorem inv_perm (a : p.Weyl) : a⁻¹.perm = a.perm⁻¹ := rfl

instance : Group p.Weyl where
  mul_assoc a b c := by
    ext j
    · simp only [mul_flip, mul_perm, mul_inv_rev, Pi.add_apply, Function.comp_apply,
        Equiv.Perm.mul_apply, add_assoc]
    · simp [mul_assoc]
  one_mul a := by
    ext j
    · simp
    · simp
  mul_one a := by
    ext j
    · simp
    · simp
  inv_mul_cancel a := by
    ext j
    · show -(a.flip (a.perm j)) + a.flip ((a.perm⁻¹)⁻¹ j) = 0
      rw [inv_inv]; exact neg_add_cancel _
    · simp

instance : Finite p.Weyl :=
  Finite.of_injective (fun a : p.Weyl => (a.flip, a.perm))
    (fun _ _ h => Weyl.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

end Weyl

/-- Permutations of the GL blocks preserving their classes. -/
def blockStabilizer : Subgroup (Equiv.Perm (Fin p.t)) where
  carrier := {σ | ∀ j, p.gl (σ j) = p.gl j}
  one_mem' := fun _ => rfl
  mul_mem' {σ τ} hσ hτ j := by
    change p.gl (σ (τ j)) = p.gl j
    rw [hσ, hτ]
  inv_mem' {σ} hσ j := by
    have h := hσ (σ⁻¹ j)
    rw [show σ (σ⁻¹ j) = j by simp] at h
    exact h.symm

theorem Weyl.preserves_inv (a : p.Weyl) (j : Fin p.t) : p.gl (a.perm⁻¹ j) = p.gl j :=
  (a⁻¹).preserves j

/-- The finite group `𝒩` of p. 30: residual components times signed block permutations. -/
abbrev Normalizer := Multiplicative (B.P p.residual).family.Full × p.Weyl

instance : Finite p.Normalizer := by
  have : Finite (B.P p.residual).family.Full :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have : Finite (Multiplicative (B.P p.residual).family.Full) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  infer_instance

/-- The class of a representative word in the finite group. -/
def word (u : p.Word) : p.Normalizer :=
  (Multiplicative.ofAdd ((B.P p.residual).family.centralRelations.mkQ u.s₀), u.toWeyl)

theorem word_surjective : Function.Surjective p.word := by
  rintro ⟨a, w⟩
  obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ (Multiplicative.toAdd a)
  exact ⟨⟨w, s⟩, Prod.ext (by simp [word, hs]) rfl⟩

/-- Residual elements of `S_ψ(M)`. -/
def residualGen : Multiplicative (B.P p.residual).family.Full →* p.Normalizer :=
  MonoidHom.inl _ _

/-- Unsigned permutations of blocks of the same class. -/
def permGen : p.blockStabilizer →* p.Normalizer where
  toFun σ := (1, ⟨0, σ.1, σ.2⟩)
  map_one' := rfl
  map_mul' σ τ := by
    refine Prod.ext (by simp) (Weyl.ext ?_ rfl)
    funext j
    simp

/-- The sign change on the block in position `j`. -/
def reflGen (j : Fin p.t) : p.Normalizer := (1, ⟨Pi.single j 1, 1, fun _ => rfl⟩)

/-- Pure sign changes. -/
def flipGen : Multiplicative (Fin p.t → ZMod 2) →* p.Normalizer where
  toFun f := (1, ⟨Multiplicative.toAdd f, 1, fun _ => rfl⟩)
  map_one' := rfl
  map_mul' f g := by
    refine Prod.ext (by simp) (Weyl.ext ?_ rfl)
    funext j
    simp

theorem closure_generators :
    Subgroup.closure (Set.range p.residualGen ∪ Set.range p.permGen ∪ Set.range p.reflGen) =
      ⊤ := by
  set S := Subgroup.closure (Set.range p.residualGen ∪ Set.range p.permGen ∪
    Set.range p.reflGen)
  have hres : ∀ a, p.residualGen a ∈ S := fun a =>
    Subgroup.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
  have hperm : ∀ σ, p.permGen σ ∈ S := fun σ =>
    Subgroup.subset_closure (Or.inl (Or.inr ⟨σ, rfl⟩))
  have hrefl : ∀ j, p.reflGen j ∈ S := fun j =>
    Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
  have hflip : ∀ f : Fin p.t → ZMod 2, p.flipGen (Multiplicative.ofAdd f) ∈ S := by
    intro f
    change Multiplicative.ofAdd f ∈ S.comap p.flipGen
    rw [← Finset.univ_sum_single f, ofAdd_sum]
    refine Subgroup.prod_mem _ fun j _ => ?_
    rw [Subgroup.mem_comap]
    have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h2 (f j) with h | h
    · rw [h, Pi.single_zero, ofAdd_zero, map_one]
      exact S.one_mem
    · rw [h]
      exact hrefl j
  rw [eq_top_iff]
  rintro ⟨a, w⟩ -
  have hw : ((a, w) : p.Normalizer) = p.residualGen a *
      (p.flipGen (Multiplicative.ofAdd w.flip) * p.permGen ⟨w.perm, w.preserves⟩) := by
    refine Prod.ext (by simp [residualGen, flipGen, permGen]) (Weyl.ext ?_ ?_)
    · funext j
      simp [residualGen, flipGen, permGen]
    · simp [residualGen, flipGen, permGen]
  rw [hw]
  exact S.mul_mem (hres a) (S.mul_mem (hflip _) (hperm _))

/-- The residual blocks include into the ambient ones (AGIKMS p. 30). -/
theorem blockInclusion : BlockInclusion p.keep (B.P x).family (B.P p.residual).family where
  iso j k := by
    change (B.P x).block (p.places (.inl j)) = (B.P x).block (p.places (.inl k)) ↔
      (B.P p.residual).block j = (B.P p.residual).block k
    rw [p.keeps, p.keeps]
  central := by
    have hz : ∀ (ι : Type i) [Fintype ι], z ι = ∑ i : ι, e i := by
      intro ι _
      funext k
      simp [z, e, Finset.sum_apply]
    have hpad : BlockProjection.pad p.keep (z (B.P p.residual).I) =
        ∑ k, e (p.places (.inl k)) := by
      simp [BlockProjection.pad, z]
    rw [hpad, hz, ← Equiv.sum_comp p.places, Fintype.sum_sum_type, add_sub_cancel_left,
      Fintype.sum_prod_type]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Fintype.sum_bool]
    exact Submodule.subset_span ⟨_, _, (p.inserts j true).trans (p.inserts j false).symm, rfl⟩

/-- Flipped good blocks contribute the class of their first copy. -/
def flipPart (w : p.Weyl) : (B.P x).family.Full :=
  ∑ j : {j // B.C.goodType (B.P x).group (p.gl j)},
    w.flip j.val • (B.P x).family.gen (p.places (.inr (j, false)))

theorem gen_place {j k : {j // B.C.goodType (B.P x).group (p.gl j)}} (h : p.gl j.val = p.gl k.val)
    (b c : Bool) : (B.P x).family.gen (p.places (.inr (j, b))) =
      (B.P x).family.gen (p.places (.inr (k, c))) :=
  GoodFamily.gen_eq _ ((p.inserts j b).trans (h.trans (p.inserts k c).symm))

theorem flipPart_mul (a b : p.Weyl) : p.flipPart (a * b) = p.flipPart a + p.flipPart b := by
  let σ : {j // B.C.goodType (B.P x).group (p.gl j)} ≃ {j // B.C.goodType (B.P x).group (p.gl j)} :=
    Equiv.subtypeEquiv a.perm⁻¹ fun j => by rw [Weyl.preserves_inv]
  simp only [flipPart, Weyl.mul_flip, Pi.add_apply, Function.comp_apply, add_smul,
    Finset.sum_add_distrib, add_right_inj]
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · simp [σ]
  · exact p.gen_place (a.preserves j.val) _ _

/-- The sign part of the component projection. -/
def flipHom : p.Weyl →* Multiplicative (B.P x).family.Full where
  toFun w := Multiplicative.ofAdd (p.flipPart w)
  map_one' := by simp [flipPart]
  map_mul' a b := by rw [flipPart_mul, ofAdd_add]

/-- The projection of `𝒩` to the ambient packet quotient `𝒜_ψ`. -/
def componentHom : p.Normalizer →* Multiplicative (B.P x).family.Full :=
  MonoidHom.coprod (AddMonoidHom.toMultiplicative p.blockInclusion.inclusion.toAddMonoidHom)
    p.flipHom

theorem componentHom_word (u : p.Word) :
    p.componentHom (p.word u) =
      Multiplicative.ofAdd ((B.P x).family.centralRelations.mkQ (p.component u)) := by
  rw [componentHom, MonoidHom.coprod_apply]
  change Multiplicative.ofAdd (p.blockInclusion.inclusion
      ((B.P p.residual).family.centralRelations.mkQ u.s₀) + p.flipPart u.toWeyl) = _
  congr 1
  rw [component, map_add, map_sum, BlockInclusion.inclusion_mkQ]
  simp only [flipPart, GoodFamily.gen, map_smul]

theorem componentHom_residual (a : Multiplicative (B.P p.residual).family.Full) :
    p.componentHom (p.residualGen a) =
      Multiplicative.ofAdd (p.blockInclusion.inclusion (Multiplicative.toAdd a)) := by
  simp [componentHom, residualGen]

theorem componentHom_perm (σ : p.blockStabilizer) : p.componentHom (p.permGen σ) = 1 := by
  simp [componentHom, permGen, flipHom, flipPart]

theorem componentHom_refl_good (j : Fin p.t) (h : B.C.goodType (B.P x).group (p.gl j)) :
    p.componentHom (p.reflGen j) =
      Multiplicative.ofAdd ((B.P x).family.gen (p.places (.inr (⟨j, h⟩, false)))) := by
  simp only [componentHom, reflGen, MonoidHom.coprod_apply, map_one, one_mul]
  change Multiplicative.ofAdd (p.flipPart _) = _
  congr 1
  rw [flipPart, Finset.sum_eq_single ⟨j, h⟩]
  · simp
  · intro k _ hk
    have : k.val ≠ j := fun hkj => hk (Subtype.ext hkj)
    simp [this]
  · simp

theorem componentHom_refl_bad (j : Fin p.t) (h : ¬ B.C.goodType (B.P x).group (p.gl j)) :
    p.componentHom (p.reflGen j) = 1 := by
  simp only [componentHom, reflGen, MonoidHom.coprod_apply, map_one, one_mul]
  change Multiplicative.ofAdd (p.flipPart _) = 1
  rw [ofAdd_eq_one, flipPart]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : k.val ≠ j := fun hkj => h (hkj ▸ k.2)
  simp [this]

end PacketTable.Presentation
end Langlands.Endoscopy.Classification
