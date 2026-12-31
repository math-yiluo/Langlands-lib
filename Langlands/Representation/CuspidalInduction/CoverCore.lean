import Langlands.Representation.CuspidalInduction.Statement
import Mathlib.FieldTheory.Finite.Basic

/-! Finite central covers and their specified scalar kernels (Definition A.1).
The structure maps use the subspace topology on the kernel. -/
noncomputable section
namespace CuspidalInduction.Cover
variable {κ G E V : Type*} [Field κ] [Group G] [Group E] {q : E →* G}
    [AddCommGroup V] [Module κ V]

structure Extension [TopologicalSpace G] [TopologicalSpace E] (q : E →* G) : Prop where
  onto : Function.Surjective q
  cont : Continuous q
  opened : IsOpenMap q
  finite : (q.ker : Set E).Finite
  central : q.ker ≤ Subgroup.center E

def Genuine (χ : q.ker →* κˣ) (π : Representation κ E V) : Prop :=
  Function.Injective χ ∧ ∀ z : q.ker, ∀ v : V, π z.val v = (χ z : κ) • v

/-- Direct presentation with the given finite subgroup of scalars. -/
def character {μ : Subgroup κˣ} (e : q.ker ≃* μ) : q.ker →* κˣ :=
  μ.subtype.comp e.toMonoidHom

theorem character_injective {μ : Subgroup κˣ} (e : q.ker ≃* μ) :
    Function.Injective (character e) :=
  Subtype.val_injective.comp e.injective

theorem genuine_iff {μ : Subgroup κˣ} (e : q.ker ≃* μ) (π : Representation κ E V) :
    Genuine (character e) π ↔ ∀ z : μ, ∀ v : V, π (e.symm z).val v = (z.val : κ) • v := by
  constructor
  · intro h z v
    have a := h.2 (e.symm z) v
    change _ = ((e (e.symm z)).val : κ) • v at a
    rwa [e.apply_symm_apply] at a
  · intro h
    refine ⟨character_injective e, fun z v => ?_⟩
    have a := h (e z) v
    rwa [e.symm_apply_apply] at a

theorem kernel_units [Finite q.ker] {χ : q.ker →* κˣ} (inj : Function.Injective χ) :
    IsUnit (Nat.card q.ker : κ) := by
  let e : q.ker ≃* χ.range := MonoidHom.ofInjective inj
  let _ : Fintype q.ker := Fintype.ofFinite _
  let _ : Fintype χ.range := Fintype.ofEquiv q.ker e.toEquiv
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  exact isUnit_iff_ne_zero.mpr (FiniteField.card_cast_subgroup_card_ne_zero χ.range)

theorem full_preimage {T : Type*} [MulAction G T] (q : E →* G) (x : T) :
    letI := MulAction.compHom T q
    MulAction.stabilizer E x = (MulAction.stabilizer G x).comap q := by
  let _ := MulAction.compHom T q
  exact SetLike.ext fun _ => Iff.rfl

variable [TopologicalSpace G] [TopologicalSpace E] [T2Space E]
    {χ : q.ker →* κˣ} {π : Representation κ E V}

theorem kernel_model (ext : Extension q) (g : Genuine χ π) :
    Finite q.ker ∧ DiscreteTopology q.ker ∧ IsCyclic q.ker ∧
      ∃ e : q.ker ≃* χ.range, ∀ z : q.ker, ∀ v : V,
        π z.val v = ((e z).val : κ) • v := by
  let _ : Finite q.ker := ext.finite
  refine ⟨inferInstance, inferInstance, ?_, MonoidHom.ofInjective g.1, fun z v => g.2 z v⟩
  exact isCyclic_of_injective_ringHom ((Units.coeHom κ).comp χ) (Units.val_injective.comp g.1)

end CuspidalInduction.Cover
