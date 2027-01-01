import Langlands.Representation.Parahoric.Coefficients.Average
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.CuspidalInduction.Movement

/-! Selections of isomorphism classes of irreducible smooth modules. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
universe uk u

structure Sel (κ : Type uk) [Field κ] (K : Type u) [Group K] [TopologicalSpace K] where
  keep : S κ K → Prop
  simple : ∀ {N}, keep N → N.IsIrreducible
  iso : ∀ {N M}, (N ≅ M) → keep N → keep M

variable {κ : Type uk} [Field κ] {K : Type u} [Group K] [TopologicalSpace K]

namespace Sel
variable {e f : Sel κ K}

theorem ext (h : ∀ N, e.keep N ↔ f.keep N) : e = f := by
  cases e
  cases f
  congr
  exact funext fun N => propext (h N)

instance : PartialOrder (Sel κ K) where
  le e f := ∀ ⦃N⦄, e.keep N → f.keep N
  le_refl _ _ := id
  le_trans _ _ _ h k _ he := k (h he)
  le_antisymm _ _ h k := ext fun _ => ⟨fun he => h he, fun hf => k hf⟩

instance : Lattice (Sel κ K) where
  sup e f := ⟨fun N => e.keep N ∨ f.keep N, fun h => h.elim e.simple f.simple,
    fun i h => h.imp (e.iso i) (f.iso i)⟩
  le_sup_left _ _ _ := Or.inl
  le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h k _ he := he.elim (fun a => h a) (fun a => k a)
  inf e f := ⟨fun N => e.keep N ∧ f.keep N, fun h => e.simple h.1,
    fun i h => ⟨e.iso i h.1, f.iso i h.2⟩⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ h k _ he := ⟨h he, k he⟩

instance : BoundedOrder (Sel κ K) where
  bot := ⟨fun _ => False, fun h => h.elim, fun _ h => h.elim⟩
  bot_le _ _ h := h.elim
  top := ⟨fun N => N.IsIrreducible, id, fun i => isIrreducible_of_iso i⟩
  le_top e _ := e.simple

def Finite (e : Sel κ K) : Prop :=
  ∃ A : Set (S κ K), A.Finite ∧ ∀ ⦃N⦄, e.keep N → ∃ M ∈ A, Nonempty (M ≅ N)

theorem Finite.mono (hf : f.Finite) (h : e ≤ f) : e.Finite := by
  obtain ⟨A,ha,hf⟩ := hf
  exact ⟨A,ha,fun _ he => hf (h he)⟩

end Sel

variable {G : Type u} [Group G] [TopologicalSpace G] {H J : Subgroup G} {g : G}

def restr (h : H ≤ J) (N : S κ J) : S κ H :=
  SmoothRep.of (N.representation.comp (Subgroup.inclusion h))
    (isSmooth_comp _ (continuous_subtype_val.subtype_mk _) N.isSmooth)

def Appears (M N : S κ K) : Prop := ∃ f : M ⟶ N, ∃ x, hom f x ≠ 0

def Sel.up (e : Sel κ H) (h : H ≤ J) : Sel κ J where
  keep N := N.IsIrreducible ∧ ∃ M, e.keep M ∧ Appears M (restr h N)
  simple a := a.1
  iso := by
    rintro N P i ⟨irr,M,hm,f,x,nz⟩
    let j : restr h N ⟶ restr h P := ofHom {
      toLinearMap := (hom i.hom).toLinearMap
      isIntertwining' a := (hom i.hom).isIntertwining' (Subgroup.inclusion h a) }
    refine ⟨isIrreducible_of_iso i irr, M, hm, f ≫ j, x, ?_⟩
    exact (map_ne_zero_iff (equivOfIso i).toLinearEquiv (equivOfIso i).toLinearEquiv.injective).mpr nz

theorem Sel.up_mono {e f : Sel κ H} (le : e ≤ f) (h : H ≤ J) : e.up h ≤ f.up h := by
  rintro N ⟨hi,M,hm,w⟩
  exact ⟨hi,M,le hm,w⟩

def Conj (c : MovesGroup g H J) (M : S κ H) (N : S κ J) (a : M ≃ₗ[κ] N) : Prop :=
  ∀ (i : H) x, a (M.representation i x) = N.representation ⟨_,(c _).mp i.property⟩ (a x)

def Sel.Moves (c : MovesGroup g H J) (e : Sel κ H) (f : Sel κ J) : Prop :=
  ∀ {M : S κ H} {N : S κ J} {a : M ≃ₗ[κ] N}, Conj c M N a → (e.keep M ↔ f.keep N)

end CuspidalInduction.LocalCenter
