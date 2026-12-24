import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RepresentationTheory.Basic

/-! # Degree-zero place divisors for rigid cocharacters

The numerator and augmentation relations of Kaletha, *Global rigid inner
forms*, §3.7. The presentation by elementary differences also permits an
infinite set of positions. At any level satisfying the fixed point condition
it gives the ordinary augmentation relations on the smaller lattice.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Finsupp

universe u v w

/-- The Galois action on the larger cocharacter group and the embedded
smaller group. The degree-zero construction also works with torsion. -/
structure CocharacterData (Γ : Type u) [Group Γ] (Y : Type v) [AddCommGroup Y] where
  act : Representation ℤ Γ Y
  inner : Submodule ℤ Y
  stable : ∀ σ y, y ∈ inner → act σ y ∈ inner

namespace CocharacterData

variable {Γ : Type u} [Group Γ] {Y : Type v} [AddCommGroup Y] {X : Type w}
  (C : CocharacterData Γ Y)

/-- Sum the coefficients of a finitely supported divisor. -/
def degree : (X →₀ Y) →ₗ[ℤ] Y := lsum ℤ fun _ => LinearMap.id

@[simp] theorem degree_single (x : X) (y : Y) : degree (single x y) = y := by
  rw [degree, lsum_single, LinearMap.id_apply]

/-- The residue in the quotient of the two lattices is supported on `D`. -/
def supportedMod (D : Set X) : Submodule ℤ (X →₀ Y) where
  carrier := {f | ∀ x ∉ D, f x ∈ C.inner}
  zero_mem' _ _ := C.inner.zero_mem
  add_mem' hf hg x hx := C.inner.add_mem (hf x hx) (hg x hx)
  smul_mem' n _ hf x hx := C.inner.smul_mem n (hf x hx)

/-- The preimage of the degree-zero divisors supported on the chosen lifts
in the quotient of the two lattices. -/
def numerator (D : Set X) : Submodule ℤ (X →₀ Y) :=
  LinearMap.ker degree ⊓ C.supportedMod D

theorem mem_numerator {D : Set X} {f : X →₀ Y} : f ∈ C.numerator D ↔
    degree f = 0 ∧ ∀ x ∉ D, f x ∈ C.inner := Iff.rfl

theorem single_mem_supportedMod (D : Set X) (x : X) (y : Y) (hy : y ∈ C.inner) :
    single x y ∈ C.supportedMod D := by
  intro z _
  by_cases h : x = z
  · subst z
    simpa only [single_eq_same] using hy
  · rw [single_eq_of_ne (Ne.symm h)]
    exact C.inner.zero_mem

variable [MulAction Γ X]

/-- Simultaneous translation of a place and its cocharacter. -/
def translate (σ : Γ) : (X →₀ Y) →ₗ[ℤ] (X →₀ Y) :=
  lsum ℤ fun x => (lsingle (σ • x)).comp (C.act σ)

@[simp] theorem translate_single (σ : Γ) (x : X) (y : Y) :
    C.translate σ (single x y) = single (σ • x) (C.act σ y) := by
  rw [translate, lsum_single, LinearMap.comp_apply, lsingle_apply]

/-- An elementary difference at one place. -/
def delta (σ : Γ) (x : X) : Y →ₗ[ℤ] (X →₀ Y) :=
  (lsingle (σ • x)).comp (C.act σ) - lsingle x

theorem delta_apply (σ : Γ) (x : X) (y : Y) :
    C.delta σ x y = single (σ • x) (C.act σ y) - single x y := rfl

variable (X) in
/-- Augmentation on degree-zero divisors with coefficients in the smaller
group. -/
def augmentation : Submodule ℤ (X →₀ Y) :=
  Submodule.span ℤ {d | ∃ (σ : Γ) (f : X →₀ Y), degree f = 0 ∧ (∀ x, f x ∈ C.inner) ∧
    d = C.translate σ f - f}

variable (X) in
/-- Present the relations by pairs of places and by transport of a fixed
coefficient. The second family is redundant if each element fixes a place. -/
def relations : Submodule ℤ (X →₀ Y) :=
  Submodule.span ℤ {d | ∃ (σ : Γ) (x : X) (y : Y), y ∈ C.inner ∧
    ((∃ z : X, d = C.delta σ x y - C.delta σ z y) ∨
     (C.act σ y = y ∧ d = C.delta σ x y))}

theorem pair_mem (σ : Γ) (x z : X) (y : Y) (hy : y ∈ C.inner) :
    C.delta σ x y - C.delta σ z y ∈ C.relations X :=
  Submodule.subset_span ⟨σ, x, y, hy, Or.inl ⟨z, rfl⟩⟩

theorem fixed_mem (σ : Γ) (x : X) (y : Y) (hy : y ∈ C.inner) (h : C.act σ y = y) :
    C.delta σ x y ∈ C.relations X :=
  Submodule.subset_span ⟨σ, x, y, hy, Or.inr ⟨h, rfl⟩⟩

theorem relations_le (D : Set X) : C.relations X ≤ C.numerator D := by
  apply Submodule.span_le.mpr
  rintro d ⟨σ, x, y, hy, hd⟩
  have h (z : X) : C.delta σ z y ∈ C.supportedMod D :=
    (C.supportedMod D).sub_mem (C.single_mem_supportedMod D _ _ (C.stable σ y hy))
      (C.single_mem_supportedMod D _ _ hy)
  rcases hd with ⟨z, rfl⟩ | ⟨he, rfl⟩
  · exact ⟨by simp [LinearMap.mem_ker, delta_apply], (C.supportedMod D).sub_mem (h x) (h z)⟩
  · exact ⟨by simp [LinearMap.mem_ker, delta_apply, he], h x⟩

theorem augmentation_le : C.augmentation X ≤ C.relations X := by
  apply Submodule.span_le.mpr
  rintro d ⟨σ, f, hf, hy, rfl⟩
  by_cases h : Nonempty X
  · let z := h.some
    have he : C.translate σ f - f =
        ∑ x ∈ f.support, (C.delta σ x (f x) - C.delta σ z (f x)) := by
      have ht : ∑ x ∈ f.support, f x = 0 := hf
      have hs : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
      rw [Finset.sum_sub_distrib, ← map_sum, ht, map_zero, sub_zero]
      conv_lhs => rw [← hs, map_sum, ← Finset.sum_sub_distrib]
      simp only [delta_apply, translate_single]
    rw [he]
    exact Submodule.sum_mem _ fun x _ => C.pair_mem σ x z _ (hy x)
  · have h0 : f = 0 := by ext x; exact (h ⟨x⟩).elim
    rw [h0, map_zero, sub_zero]
    exact Submodule.zero_mem _

theorem relations_eq_augmentation (h : ∀ σ : Γ, ∃ x : X, σ • x = x) :
    C.relations X = C.augmentation X := by
  refine le_antisymm (Submodule.span_le.mpr ?_) C.augmentation_le
  rintro d ⟨σ, x, y, hy, hd⟩
  have hp (z : X) : C.delta σ x y - C.delta σ z y ∈ C.augmentation X := by
    refine Submodule.subset_span ⟨σ, single x y - single z y, by simp, ?_, ?_⟩
    · exact fun w => (C.supportedMod ∅).sub_mem (C.single_mem_supportedMod ∅ x y hy)
        (C.single_mem_supportedMod ∅ z y hy) w (Set.notMem_empty w)
    · rw [map_sub, translate_single, translate_single, delta_apply, delta_apply]
      abel
  rcases hd with ⟨z, rfl⟩ | ⟨he, rfl⟩
  · exact hp z
  · obtain ⟨z, hz⟩ := h σ
    change C.delta σ x y ∈ C.augmentation X
    simpa only [delta_apply, he, hz, sub_self, sub_zero] using hp z

/-- The quotient of the numerator by the relations, realized inside the
quotient of all divisors to allow termwise calculations. -/
def plus (D : Set X) : Submodule ℤ ((X →₀ Y) ⧸ C.relations X) :=
  (C.numerator D).map (C.relations X).mkQ

/-- Torsion in the rigid cocharacter group. -/
abbrev PlusTor (D : Set X) := ↥(Submodule.torsion ℤ (C.plus D))

theorem mk_mem_plus_iff (D : Set X) (f : X →₀ Y) :
    (C.relations X).mkQ f ∈ C.plus D ↔ f ∈ C.numerator D := by
  constructor
  · rintro ⟨g, hg, e⟩
    have h : f - g ∈ C.relations X := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, e, sub_self]
    simpa only [sub_add_cancel] using (C.numerator D).add_mem (C.relations_le D h) hg
  · exact fun hf => ⟨f, hf, rfl⟩

end CocharacterData

end Langlands.Endoscopy.Rigid.Global
