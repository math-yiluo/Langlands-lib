import Langlands.Ngo.Hitchin.ComponentSheavesProof
import Langlands.Ngo.Hitchin.PointedAnisotropic
import Mathlib.LinearAlgebra.FreeModule.ModN

/-! # A uniform finite cocharacter quotient on the pointed anisotropic base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

universe u v w
open AlgebraicGeometry CategoryTheory Representation
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.EtaleRelationQuotient
open Langlands.Topology (FrontierStratification)

namespace Langlands.Ngo.Nonstandard
open Hitchin

variable {G : Type v} [Group G] [Finite G] {M : Type u} [AddCommGroup M]
    (ρ : Representation ℤ G M) {X : Scheme.{u}}

/-- The order of the ambient group annihilates the coinvariants of every
subgroup whose invariants vanish. -/
theorem order_mem_neutralRelations (P : Subgroup G × Subgroup G)
    (h : letI := latticeAction ρ; VanishingInvariants M P) (m : M) :
    Nat.card G • m ∈ neutralRelations ρ P := by
  let := Fintype.ofFinite P.2
  let σ : Representation ℤ P.2 M := ρ.comp P.2.subtype
  have hn : σ.norm m = 0 := h _ fun g hg => σ.self_norm_apply ⟨g, hg⟩ m
  have hx : Nat.card P.2 • Coinvariants.mk σ m = 0 := by
    have he := congrArg (Coinvariants.mk σ) hn
    simpa [Nat.card_eq_fintype_card, Representation.norm, LinearMap.sum_apply, map_sum] using he
  change Coinvariants.mk σ (Nat.card G • m) = 0
  obtain ⟨d, hd⟩ := P.2.card_subgroup_dvd_card
  rw [map_nsmul, hd, mul_comm, mul_smul, hx, smul_zero]

/-- Unique quotient map from the constant sheaf of cocharacters modulo `n`,
compatible with the cocharacter projection. -/
def HasComponentReduction (n : ℕ) (N : X → AddSubgroup M) : Prop :=
  ∃! q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of (ModN M n)) ⟶ sheaf N,
    Epi q ∧ (constantSheaf X.smallEtaleTopology _).map (AddCommGrpCat.ofHom (ModN.mkQ n)) ≫
      q = projection N

private theorem reduction_of_mem {n : ℕ} {N : X → AddSubgroup M} (he : Epi (projection N))
    (h : ∀ x : X, ∀ m : M, n • m ∈ N x) : HasComponentReduction n N := by
  let R := (LinearMap.range (LinearMap.lsmul ℤ M n)).toAddSubgroup
  have hR (U : X.Etale) : R ≤ common N U := by
    apply le_iInf
    rintro y _ ⟨m, rfl⟩
    simpa using h (U.hom y) m
  let t : (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ModN M n)) ⟶ presheaf N :=
    { app := fun U => transition (hR U.unop)
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective R x
        rfl }
  let q := (presheafToSheaf X.smallEtaleTopology _).map t
  let r := (constantSheaf X.smallEtaleTopology _).map (AddCommGrpCat.ofHom (ModN.mkQ (G := M) n))
  have e : r ≫ q = projection N := by
    change (presheafToSheaf X.smallEtaleTopology _).map
      ((Functor.const X.Etaleᵒᵖ).map (AddCommGrpCat.ofHom (ModN.mkQ (G := M) n))) ≫ _ = _
    rw [show q = (presheafToSheaf X.smallEtaleTopology _).map t from rfl, ← Functor.map_comp]
    rfl
  have hEpi : Epi (AddCommGrpCat.ofHom (ModN.mkQ (G := M) n)) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (QuotientAddGroup.mk'_surjective R)
  have : Epi r := by
    let f := (Functor.const X.Etaleᵒᵖ).map (AddCommGrpCat.ofHom (ModN.mkQ (G := M) n))
    have : ∀ U, Epi (f.app U) := fun _ => hEpi
    have : Epi f := NatTrans.epi_of_epi_app f
    exact (presheafToSheaf X.smallEtaleTopology _).map_epi f
  exact ⟨q, ⟨epi_of_epi_fac e, e⟩, fun _ hf => (cancel_epi r).mp (hf.2.trans e.symm)⟩

/-- Both component projections on a pointed anisotropic stratification factor
through the same constant finite group, compatibly with the lattice. -/
theorem componentReductions [Module.Free ℤ M] [Module.Finite ℤ M]
    {K : Type w} [Field K] [IsAlgClosed K] [CharZero K]
    (W₀ : (Multiplicative M →* Kˣ) → Subgroup G)
    (S : FrontierStratification X) (F : S.Index → Subgroup G × Subgroup G) (hF : Monotone F)
    (h : letI := latticeAction ρ; ∀ x : X, VanishingInvariants M (F (S.label x))) :
    Finite (ModN M (Nat.card G)) ∧
      HasComponentReduction (Nat.card G) (neutralRelations ρ ∘ F ∘ S.label) ∧
      HasComponentReduction (Nat.card G) (componentRelations ρ W₀ ∘ F ∘ S.label) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨hn, hc, _⟩ := componentSheaves X S G M ρ K W₀ F hF
  obtain ⟨_, _, _, _, hinc⟩ := (cocharacterRelations.{v,u,w,u} M K).2 G ρ W₀
  refine ⟨inferInstance, reduction_of_mem hn.2.1 ?_, reduction_of_mem hc.2.1 ?_⟩
  · exact fun x m => order_mem_neutralRelations ρ _ (h x) m
  · exact fun x m => (hinc _).2 (order_mem_neutralRelations ρ _ (h x) m)

end Langlands.Ngo.Nonstandard
