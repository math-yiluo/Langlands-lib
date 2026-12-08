import Langlands.GroupTheory.LangFixedOrbit
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The fixed cosets in Kottwitz's abstract descent argument. -/

namespace Langlands.BaseChange.Unitary

open Langlands.GroupTheory

universe u

variable {A : Type u} [Group A]

/-- The subgroup fixed by a multiplicative automorphism. -/
def fixedSubgroup (τ : MulAut A) : Subgroup A :=
  τ.toMonoidHom.eqLocus (MonoidHom.id A)

@[simp] theorem mem_fixedSubgroup (τ : MulAut A) (x : A) :
    x ∈ fixedSubgroup τ ↔ τ x = x := Iff.rfl

/-- Restrict an automorphism to a subgroup invariant under it and its inverse. -/
def restrictAut (τ : MulAut A) (L : Subgroup A) (h : ∀ x, τ x ∈ L ↔ x ∈ L) : MulAut L where
  toFun x := ⟨τ x, (h x).mpr x.property⟩
  invFun x := ⟨τ.symm x, (h (τ.symm x)).mp (by simp [x.property])⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply x)
  right_inv x := Subtype.ext (τ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul τ (x : A) y)

@[simp] theorem restrictAut_apply (τ : MulAut A) (L : Subgroup A)
    (h : ∀ x, τ x ∈ L ↔ x ∈ L) (x : L) : (restrictAut τ L h x : A) = τ x := rfl

private def subgroupPreserving (L : Subgroup A) : Subgroup (MulAut A) where
  carrier := {τ | ∀ x, τ x ∈ L ↔ x ∈ L}
  one_mem' := fun _ => Iff.rfl
  mul_mem' {σ τ} hσ hτ := fun x => (hσ (τ x)).trans (hτ x)
  inv_mem' {τ} hτ := fun x => by simpa [MulAut.apply_inv_self] using (hτ (τ⁻¹ x)).symm

theorem aut_zpow_mem_iff {σ : MulAut A} {L : Subgroup A}
    (h : ∀ x, σ x ∈ L ↔ x ∈ L) (n : ℤ) (x : A) : (σ ^ n) x ∈ L ↔ x ∈ L :=
  ((subgroupPreserving L).zpow_mem (show σ ∈ subgroupPreserving L from h) n) x

theorem aut_pow_mem_iff {σ : MulAut A} {L : Subgroup A}
    (h : ∀ x, σ x ∈ L ↔ x ∈ L) (n : ℕ) (x : A) : (σ ^ n) x ∈ L ↔ x ∈ L :=
  ((subgroupPreserving L).pow_mem (show σ ∈ subgroupPreserving L from h) n) x

/-- Kottwitz's group, degree and subgroup satisfying conditions (a), (b) and (c).
The stability field expresses equality with the image under `σ` by membership. -/
structure KottwitzLevel (A : Type u) [Group A] where
  σ : MulAut A
  l : ℕ
  l_pos : 0 < l
  KL : Subgroup A
  stable : ∀ x, σ x ∈ KL ↔ x ∈ KL
  lang : LangSurjective (restrictAut σ KL stable)
  langPow : LangSurjective (restrictAut (σ ^ l) KL (aut_pow_mem_iff stable l))

namespace KottwitzLevel

variable (D : KottwitzLevel A)

/-- The fixed group `G`. -/
abbrev G : Subgroup A := fixedSubgroup D.σ

/-- The fixed group `G_E`. -/
abbrev GE : Subgroup A := fixedSubgroup (D.σ ^ D.l)

/-- The level `K = G ∩ K_L` as a subgroup of `G`. -/
abbrev K : Subgroup D.G := D.KL.comap D.G.subtype

/-- The level `K_E = G_E ∩ K_L` as a subgroup of `G_E`. -/
abbrev KE : Subgroup D.GE := D.KL.comap D.GE.subtype

end KottwitzLevel

/-- Map a coset of the intersection in `H` to the corresponding ambient coset. -/
def cosetEmbedding (L H : Subgroup A) : H ⧸ L.comap H.subtype ↪ A ⧸ L where
  toFun := Quotient.map' ((↑) : H → A) fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact h
  inj' := Quotient.ind₂' fun x y h => by
    change (QuotientGroup.mk (x : A) : A ⧸ L) = QuotientGroup.mk (y : A) at h
    exact QuotientGroup.eq.mpr (QuotientGroup.eq (s := L).mp h)

@[simp] theorem cosetEmbedding_mk (L H : Subgroup A) (x : H) :
    cosetEmbedding L H (QuotientGroup.mk x) = QuotientGroup.mk (x : A) := rfl

/-- The action of a level-preserving automorphism on the ambient coset set. -/
def cosetAut (τ : MulAut A) (L : Subgroup A) (h : ∀ x, τ x ∈ L ↔ x ∈ L) :
    (A ⧸ L) → A ⧸ L :=
  Quotient.map' τ fun x y hxy => by
    rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul, h]
    exact QuotientGroup.leftRel_apply.mp hxy

@[simp] theorem cosetAut_mk (τ : MulAut A) (L : Subgroup A) (h : ∀ x, τ x ∈ L ↔ x ∈ L)
    (x : A) : cosetAut τ L h (QuotientGroup.mk x) = QuotientGroup.mk (τ x) := rfl

/-- The fixed sets of `σ` and `σ^l` on `A / K_L` are the images of `G / K`
and `G_E / K_E`, respectively. -/
def KottwitzFixedCosetsStatement : Prop :=
  ∀ {A : Type u} [Group A] (D : KottwitzLevel A),
    {q | cosetAut D.σ D.KL D.stable q = q} = Set.range (cosetEmbedding D.KL D.G) ∧
    {q | cosetAut (D.σ ^ D.l) D.KL (aut_pow_mem_iff D.stable D.l) q = q} =
      Set.range (cosetEmbedding D.KL D.GE)

end Langlands.BaseChange.Unitary
