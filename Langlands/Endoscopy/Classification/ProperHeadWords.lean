import Langlands.Endoscopy.Classification.ProperHeadCorner
import Langlands.Representation.Hecke.UniformFixedLevelBounds

/-! # Finite trace tests independent of the comparison label -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open Hecke HeckeAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe g r

namespace CornerWords
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (S : Finset A) (ρ : A →ₐ[ℂ] B)

/-- Distinct products represented by words of length at most the given bound. -/
def products : ℕ → Finset A
  | 0 => {1}
  | n + 1 => products n ∪ S.biUnion (fun x => (products n).image (x * ·))

omit [Algebra ℂ A] in
theorem products_mono : Monotone (products S) :=
  monotone_nat_of_le_succ fun n => by rw [products]; exact Finset.subset_union_left

omit [Algebra ℂ A] in
theorem one_mem (n : ℕ) : (1 : A) ∈ products S n :=
  products_mono S (Nat.zero_le n) (by simp [products])

def images (n : ℕ) : Submodule ℂ B := Submodule.span ℂ (ρ '' (products S n : Set A))

theorem images_mono : Monotone (images S ρ) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (products_mono S h))

theorem advance (n : ℕ) {x : A} (hx : x ∈ S) {y : B} (hy : y ∈ images S ρ n) :
    ρ x * y ∈ images S ρ (n+1) := by
  have h : images S ρ n ≤ (images S ρ (n+1)).comap (LinearMap.mulLeft ℂ (ρ x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change ρ x * ρ z ∈ images S ρ (n+1)
    rw [← map_mul]
    apply Submodule.subset_span
    refine ⟨x*z,?_,rfl⟩
    rw [products]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,
      Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩)
  exact h hy

theorem stable {n : ℕ} (hs : images S ρ (n+1) ≤ images S ρ n)
    {x : A} (hx : x ∈ Algebra.adjoin ℂ (S : Set A)) : ρ x ∈ images S ρ n := by
  have h : ∀ z ∈ images S ρ n, ρ x * z ∈ images S ρ n := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact fun _ hz => hs (advance S ρ n hx hz)
    | algebraMap r =>
      intro z hz
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hz
    | add x y _ _ ih jh =>
      intro z hz
      rw [map_add,add_mul]
      exact Submodule.add_mem _ (ih z hz) (jh z hz)
    | mul x y _ _ ih jh =>
      intro z hz
      rw [map_mul,mul_assoc]
      exact ih _ (jh z hz)
  have hu : (1 : B) ∈ images S ρ n := Submodule.subset_span ⟨1,one_mem S n,map_one ρ⟩
  simpa only [mul_one] using h 1 hu

variable [FiniteDimensional ℂ B]

theorem mem_images {m : ℕ} (hm : Module.finrank ℂ B ≤ m) {x : A}
    (hx : x ∈ Algebra.adjoin ℂ (S : Set A)) : ρ x ∈ images S ρ m := by
  by_cases h : ∃ i ≤ m, images S ρ (i+1) ≤ images S ρ i
  · obtain ⟨i,hi,he⟩ := h
    exact images_mono S ρ hi (stable S ρ he hx)
  have grow : ∀ i ≤ m+1, i ≤ Module.finrank ℂ (images S ρ i) := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : images S ρ i < images S ρ (i+1) :=
        lt_of_le_not_ge (images_mono S ρ (Nat.le_succ _)) fun hle =>
          h ⟨i,Nat.le_of_succ_le_succ hi,hle⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hi))
        (Submodule.finrank_lt_finrank_of_lt hlt))
  exact False.elim (Nat.not_succ_le_self m ((grow _ le_rfl).trans
    ((Submodule.finrank_le _).trans hm)))

theorem detect {m : ℕ} (hm : Module.finrank ℂ B ≤ m)
    (hS : Algebra.adjoin ℂ (S : Set A) = ⊤) (f : B →ₗ[ℂ] ℂ)
    (hf : ∀ a ∈ products S m, f (ρ a) = 0) (a : A) : f (ρ a) = 0 := by
  have h : images S ρ m ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (hf x hx)
  exact LinearMap.mem_ker.mp (h (mem_images S ρ hm (x := a) (by rw [hS]; trivial)))

end CornerWords

variable {L : LocalGroup.{g}} {d d' : L.Irr.{g,r}}

namespace DetectingLevel
variable (P : DetectingLevel d)

/-- The comparison uses only the reference dimension and the generators. -/
def lengthBound : ℕ := 2 * (Module.finrank ℂ (fixedVectors (L.model d).representation P.K.toSubgroup))^2

structure Generators where
  tests : Finset (Corner L.haar P.K P.compact)
  generate : Algebra.adjoin ℂ (tests : Set (Corner L.haar P.K P.compact)) = ⊤

theorem generators_of_sandwich (D : FixedLevelSandwich L.haar P.K P.compact) :
    Nonempty P.Generators := by
  let S := Finset.univ.image D.edge ∪ Finset.univ.image D.middle
  let A := Algebra.adjoin ℂ (S : Set (Corner L.haar P.K P.compact))
  have he : ∀ i, D.edge i ∈ A := fun i => Algebra.subset_adjoin
    (Finset.mem_union_left _ (Finset.mem_image_of_mem D.edge (Finset.mem_univ i)))
  have hm : Algebra.adjoin ℂ (Set.range D.middle) ≤ A := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image_of_mem D.middle (Finset.mem_univ j)))
  have h : ⊤ ≤ A.toSubmodule := by
    rw [← D.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,m,h,rfl⟩
    exact A.mul_mem (A.mul_mem (he i) (hm h)) (he j)
  exact ⟨S,top_unique fun x _ => h (Submodule.mem_top : x ∈ ⊤)⟩

variable {P} (C : P.Generators)

def Generators.words := CornerWords.products C.tests P.lengthBound

theorem Generators.eq_iff (d' : L.Irr.{g,r}) : d = d' ↔
    ∀ a ∈ C.words, levelTrace d P.K P.compact a = levelTrace d' P.K P.compact a := by
  refine ⟨by rintro rfl a _; rfl,fun h => ?_⟩
  have hu := h 1 (CornerWords.one_mem _ _)
  rw [levelTrace_one,levelTrace_one,Nat.cast_inj] at hu
  let V := fixedVectors (L.model d).representation P.K.toSubgroup
  let W := fixedVectors (L.model d').representation P.K.toSubgroup
  have : FiniteDimensional ℂ V := d.property.2 P.K
  have : FiniteDimensional ℂ W := d'.property.2 P.K
  let ρ := cornerAction L.haar (L.model d).representation d.property.1 P.K P.compact
  let σ := cornerAction L.haar (L.model d').representation d'.property.1 P.K P.compact
  let F : (Module.End ℂ V × Module.End ℂ W) →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ V).comp (LinearMap.fst ℂ _ _) -
    (LinearMap.trace ℂ W).comp (LinearMap.snd ℂ _ _)
  have hb : Module.finrank ℂ (Module.End ℂ V × Module.End ℂ W) ≤ P.lengthBound := by
    change Module.finrank ℂ V = Module.finrank ℂ W at hu
    change Module.finrank ℂ ((V →ₗ[ℂ] V) × (W →ₗ[ℂ] W)) ≤ 2 * (Module.finrank ℂ V)^2
    rw [Module.finrank_prod,Module.finrank_linearMap,Module.finrank_linearMap,hu,pow_two,two_mul]
  exact irr_eq_of_levelTrace (hK := P.compact) P.visible fun a => sub_eq_zero.mp
    (CornerWords.detect C.tests (ρ.prod σ) hb C.generate F (fun b h' => sub_eq_zero.mpr (h b h')) a)

end DetectingLevel
end Langlands.Endoscopy.Classification.LocalGroup
