import Langlands.Endoscopy.GlobalPacket.Blocks

/-! # Localization on the component quotients -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Packet

universe u v w

variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c}

/-- Each local good occurrence remembers one global block. The local family
may also be empty, as at a split place of a unitary group. -/
structure Localization (s : Blocks c) (κ : Type v) [Fintype κ] where
  family : GoodFamily κ
  parent : κ → s.Index

namespace Localization
variable {κ : Type v} [Fintype κ] (L : Localization s κ)

/-- Replicate a global scalar on each constituent, before passing to components. -/
def replicate : A s.Index →ₗ[ZMod 2] A κ where
  toFun x j := x (L.parent j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem replicate_z : L.replicate (z s.Index) = z κ := rfl

theorem respects : s.family.relations ≤ L.family.relations.comap L.replicate := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,h,rfl⟩
  change i = j at h
  subst j
  rw [← two_smul (R := ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  exact Submodule.zero_mem _

theorem central : s.family.centralRelations ≤ L.family.centralRelations.comap L.replicate := by
  apply sup_le
  · exact L.respects.trans (Submodule.comap_mono le_sup_left)
  · apply (Submodule.span_singleton_le_iff_mem ..).mpr
    exact (show Submodule.span (ZMod 2) {z κ} ≤ L.family.centralRelations from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))

/-- Localization on the common component quotient. -/
def full : s.family.Full →ₗ[ZMod 2] L.family.Full :=
  Submodule.mapQ _ _ L.replicate L.central

@[simp] theorem full_mk (x : A s.Index) :
    L.full (s.family.centralRelations.mkQ x) = L.family.centralRelations.mkQ (L.replicate x) := rfl

theorem full_gen (i : s.Index) :
    L.full (s.family.gen i) = ∑ j with L.parent j = i, L.family.gen j := by
  unfold GoodFamily.gen
  rw [full_mk, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply, e, replicate]

/-- Changing the occurrence indexing commutes with localization. This also
covers projections that forget occurrences when the old relations descend. -/
theorem project_full {τ : Type*} [Fintype τ] (M : Localization s τ) (f : τ ↪ κ)
    (hf : BlockProjection.Respects f L.family M.family)
    (hp : ∀ j, L.parent (f j) = M.parent j) (x : s.family.Full) :
    hf.quotient (L.full x) = M.full x := by
  obtain ⟨x,rfl⟩ := s.family.centralRelations.mkQ_surjective x
  rw [full_mk, hf.quotient_mkQ, full_mk]
  exact congrArg _ (funext fun j => congrArg x (hp j))

theorem reindex {τ : Type*} [Fintype τ] (M : Localization s τ) (f : τ ≃ κ)
    (hi : ∀ j k, L.family.iso.r (f j) (f k) → M.family.iso.r j k) :
    BlockProjection.Respects f.toEmbedding L.family M.family := by
  intro j k
  obtain ⟨a,rfl⟩ := f.surjective j
  obtain ⟨b,rfl⟩ := f.surjective k
  intro h
  change M.family.centralRelations.mkQ (BlockProjection.project f.toEmbedding (e (f.toEmbedding a))) =
    M.family.centralRelations.mkQ (BlockProjection.project f.toEmbedding (e (f.toEmbedding b)))
  rw [BlockProjection.project_e, BlockProjection.project_e]
  exact M.family.gen_eq (hi _ _ h)

/-- Non-good constituents contribute in pairs of the same dimension within
each parent. Not required for the full component quotient. -/
def PairedRemainder : Prop := ∀ i : s.Index, ∃ b : ℕ,
  (∑ j with L.parent j = i, L.family.dim j) + 2 * b = i.val.degree

theorem determinant (h : L.PairedRemainder) (x : A s.Index) :
    L.family.det (L.replicate x) = s.family.det x := by
  change (∑ j, x (L.parent j) * (L.family.dim j : ZMod 2)) =
    ∑ i : s.Index, x i * (i.val.degree : ZMod 2)
  rw [← Finset.sum_fiberwise Finset.univ L.parent]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨b,hb⟩ := h i
  rw [← hb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide,
    zero_mul, add_zero, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

theorem even_z (h : L.PairedRemainder) (hz : s.family.det (z s.Index) = 0) :
    L.family.det (z κ) = 0 := (L.determinant h (z s.Index)).trans hz

def plus (h : L.PairedRemainder) : s.family.plus →ₗ[ZMod 2] L.family.plus :=
  (L.replicate.comp s.family.plus.subtype).codRestrict L.family.plus
    (fun x => (L.determinant h x.val).trans x.property)

def sp (h : L.PairedRemainder) : s.family.Sp →ₗ[ZMod 2] L.family.Sp :=
  Submodule.mapQ _ _ (L.plus h) (fun _ hx => L.respects hx)

def even (h : L.PairedRemainder) (hz : s.family.det (z s.Index) = 0) :
    s.family.SOEven hz →ₗ[ZMod 2] L.family.SOEven (L.even_z h hz) :=
  Submodule.mapQ _ _ (L.plus h) (fun _ hx => L.central hx)

theorem sp_square (h : L.PairedRemainder) (x : s.family.Sp) :
    L.family.spMap (L.sp h x) = L.full (s.family.spMap x) := by
  obtain ⟨x,rfl⟩ := (s.family.relations.comap s.family.plus.subtype).mkQ_surjective x
  rfl

theorem even_square (h : L.PairedRemainder) (hz : s.family.det (z s.Index) = 0)
    (x : s.family.SOEven hz) :
    L.family.evenMap (L.even_z h hz) (L.even h hz x) = L.full (s.family.evenMap hz x) := by
  obtain ⟨x,rfl⟩ := (s.family.centralRelations.comap s.family.plus.subtype).mkQ_surjective x
  rfl

variable {V : Type w} {K : V → Type v} [∀ v, Fintype (K v)] (D : ∀ v, Localization s (K v))

/-- Diagonal to the unrestricted product, even for infinitely many places. -/
def diagonal : s.family.Full →ₗ[ZMod 2] (∀ v, (D v).family.Full) :=
  LinearMap.pi fun v => (D v).full

def diagonalSp (h : ∀ v, (D v).PairedRemainder) :
    s.family.Sp →ₗ[ZMod 2] (∀ v, (D v).family.Sp) :=
  LinearMap.pi fun v => (D v).sp (h v)

def diagonalEven (h : ∀ v, (D v).PairedRemainder) (hz : s.family.det (z s.Index) = 0) :
    s.family.SOEven hz →ₗ[ZMod 2] (∀ v, (D v).family.SOEven ((D v).even_z (h v) hz)) :=
  LinearMap.pi fun v => (D v).even (h v) hz

end Localization
end Langlands.Endoscopy.GlobalPacket
