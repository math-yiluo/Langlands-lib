import Langlands.Stabilization.Local.Archimedean.ArthurProjection
import Langlands.Algebra.HarishChandra.SplitCartanVerma
import Langlands.Stabilization.Local.Archimedean.ArthurDecomposition

/-! # Products in `Sym(𝔞)` and comparison of Arthur decompositions -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.HarishChandra

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

section Symmetrization

theorem ι_lie_eq (x y : L) : ιU ⁅x, y⁆ = ιU x * ιU y - ιU y * ιU x := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

theorem commute_ι_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) : Commute (ιU x) (ιU y) := by
  have h2 := ι_lie_eq x y
  rw [h, map_zero] at h2
  exact sub_eq_zero.1 h2.symm

/-- The symmetrization of a word in pairwise commuting generators is the ordered product. -/
theorem symmetrize_prod_of_commute (l : List L)
    (hl : ∀ x ∈ l, ∀ y ∈ l, Commute (ιU x) (ιU y)) :
    symmetricAlgebraSymmetrize ℂ L ((l.map (SymmetricAlgebra.ι ℂ L)).prod) = word ℂ L l := by
  rw [symmetricAlgebraSymmetrize_prod, symmetricWord_apply]
  have h : ∀ e : Equiv.Perm (Fin l.length),
      orderedWord ℂ L l.length (l.get ∘ e) = word ℂ L l := by
    intro e
    rw [orderedWord_apply, word, word]
    have hp := e.ofFn_comp_perm l.get
    rw [List.ofFn_get] at hp
    apply (hp.map _).prod_eq'
    rw [List.pairwise_map, List.pairwise_ofFn]
    intro i j _
    exact hl _ (List.get_mem _ _) _ (List.get_mem _ _)
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- On an abelian subalgebra, `abelianEnveloping` sends a product of generators to the product of
their images. -/
theorem abelianEnveloping_list_prod {A : LieSubalgebra ℂ L} (hA : IsLieAbelian A) (l : List A) :
    abelianEnveloping A ((l.map (SymmetricAlgebra.ι ℂ A)).prod) =
      (l.map fun a : A => ιU (a : L)).prod := by
  have h1 : (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A.toSubmodule.subtype))
      ((l.map (SymmetricAlgebra.ι ℂ A)).prod) =
        ((l.map (fun a : A => (a : L))).map (SymmetricAlgebra.ι ℂ L)).prod := by
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    exact SymmetricAlgebra.lift_ι_apply _ _
  rw [abelianEnveloping, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h1,
    symmetrize_prod_of_commute]
  · simp only [word, List.map_map, Function.comp_def]
  · intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    exact ArthurDecomposition.commute_ι_of_mem hA a.2 b.2

theorem abelianEnveloping_one {A : LieSubalgebra ℂ L} (hA : IsLieAbelian A) :
    abelianEnveloping A 1 = 1 := by
  simpa using abelianEnveloping_list_prod hA []

theorem abelianEnveloping_ι {A : LieSubalgebra ℂ L} (hA : IsLieAbelian A) (a : A) :
    abelianEnveloping A (SymmetricAlgebra.ι ℂ A a) = ιU (a : L) := by
  simpa using abelianEnveloping_list_prod hA [a]

theorem abelianEnveloping_algebraMap {A : LieSubalgebra ℂ L} (hA : IsLieAbelian A) (r : ℂ) :
    abelianEnveloping A (algebraMap ℂ (SymmetricAlgebra ℂ A) r) = algebraMap ℂ U r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, abelianEnveloping_one hA,
    Algebra.algebraMap_eq_smul_one]

/-- The products of generators span the symmetric algebra. -/
theorem symmetricAlgebra_span_list_prod (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Submodule.span ℂ (Set.range fun l : List M => (l.map (SymmetricAlgebra.ι ℂ M)).prod) = ⊤ := by
  set S := Set.range fun l : List M => (l.map (SymmetricAlgebra.ι ℂ M)).prod
  have hmul : ∀ a ∈ Submodule.span ℂ S, ∀ b ∈ Submodule.span ℂ S,
      a * b ∈ Submodule.span ℂ S := by
    intro a ha b hb
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨l₁, rfl⟩, _, ⟨l₂, rfl⟩, rfl⟩
    exact ⟨l₁ ++ l₂, by simp [List.prod_append]⟩
  rw [Submodule.eq_top_iff']
  intro s
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp⟩)
  | ι x => exact Submodule.subset_span ⟨[x], by simp⟩
  | mul a b ha hb => exact hmul a ha b hb
  | add a b ha hb => exact add_mem ha hb

/-- On an abelian subalgebra `𝔞`, `abelianEnveloping` is multiplicative: it is the embedding
`Sym(𝔞) = U(𝔞) ⊆ U(𝔤)`. -/
theorem abelianEnveloping_mul {A : LieSubalgebra ℂ L} (hA : IsLieAbelian A)
    (s t : SymmetricAlgebra ℂ A) :
    abelianEnveloping A (s * t) = abelianEnveloping A s * abelianEnveloping A t := by
  have hS := symmetricAlgebra_span_list_prod A
  have key : ∀ l₂ : List A, ∀ s, abelianEnveloping A (s * (l₂.map (SymmetricAlgebra.ι ℂ A)).prod) =
      abelianEnveloping A s * abelianEnveloping A ((l₂.map (SymmetricAlgebra.ι ℂ A)).prod) := by
    intro l₂ s
    have hs : s ∈ Submodule.span ℂ
        (Set.range fun l : List A => (l.map (SymmetricAlgebra.ι ℂ A)).prod) := by
      rw [hS]
      exact Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l₁, rfl⟩ := hx
      rw [← List.prod_append, ← List.map_append, abelianEnveloping_list_prod hA,
        abelianEnveloping_list_prod hA, abelianEnveloping_list_prod hA, List.map_append,
        List.prod_append]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]
  have ht : t ∈ Submodule.span ℂ
      (Set.range fun l : List A => (l.map (SymmetricAlgebra.ι ℂ A)).prod) := by
    rw [hS]
    exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l₂, rfl⟩ := hx
    exact key l₂ s
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
  | smul c x _ hx => rw [mul_smul_comm, map_smul, map_smul, hx, mul_smul_comm]

/-- The map `Sym(𝔞') → Sym(𝔞)` induced by an inclusion `𝔞' ⊆ 𝔞`. -/
def symInclusion {A' A : LieSubalgebra ℂ L} (h : A' ≤ A) :
    SymmetricAlgebra ℂ A' →ₐ[ℂ] SymmetricAlgebra ℂ A :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ A) ∘ₗ (LieSubalgebra.inclusion h).toLinearMap)

theorem symInclusion_ι {A' A : LieSubalgebra ℂ L} (h : A' ≤ A) (a : A') :
    symInclusion h (SymmetricAlgebra.ι ℂ A' a) = SymmetricAlgebra.ι ℂ A (LieSubalgebra.inclusion h a) := by
  simp [symInclusion, SymmetricAlgebra.lift_ι_apply]

theorem abelianEnveloping_symInclusion {A' A : LieSubalgebra ℂ L} (h : A' ≤ A)
    (s : SymmetricAlgebra ℂ A') :
    abelianEnveloping A (symInclusion h s) = abelianEnveloping A' s := by
  have hc : (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A.toSubmodule.subtype)).comp
      (symInclusion h) = SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A'.toSubmodule.subtype) := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    change (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A.toSubmodule.subtype))
        (symInclusion h (SymmetricAlgebra.ι ℂ A' x)) =
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A'.toSubmodule.subtype))
        (SymmetricAlgebra.ι ℂ A' x)
    rw [symInclusion_ι]
    exact (SymmetricAlgebra.lift_ι_apply _ _).trans
      (SymmetricAlgebra.lift_ι_apply ((SymmetricAlgebra.ι ℂ L) ∘ₗ A'.toSubmodule.subtype) x).symm
  simp only [abelianEnveloping, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, hc]

/-- The image of `Sym(𝔞)` commutes with the elements centralizing `𝔞`. -/
theorem abelianEnveloping_commute {A : LieSubalgebra ℂ L} (hA : IsLieAbelian A) {n : L}
    (hn : ∀ a ∈ A, ⁅a, n⁆ = 0) (s : SymmetricAlgebra ℂ A) :
    Commute (abelianEnveloping A s) (ιU n) := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [abelianEnveloping_algebraMap hA]
    exact Algebra.commute_algebraMap_left r _
  | ι x =>
    rw [abelianEnveloping_ι hA]
    exact commute_ι_of_lie_eq_zero (hn _ x.2)
  | mul a b ha hb =>
    rw [abelianEnveloping_mul hA]
    exact ha.mul_left hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_left hb

end Symmetrization

section Comparison

theorem mem_oppositeSpan {W : LieSubalgebra ℂ L} {y : U} (hy : y ∈ generatedEnveloping W) {w : L}
    (hw : w ∈ W) : y * ιU w ∈ ArthurDecomposition.rightAugmentation W :=
  Submodule.subset_span ⟨y, hy, w, hw, rfl⟩

theorem ι_mem_generatedEnveloping {W : LieSubalgebra ℂ L} {w : L} (hw : w ∈ W) :
    ιU w ∈ generatedEnveloping W :=
  Algebra.subset_adjoin ⟨w, hw, rfl⟩

/-- If `ad n` preserves `𝔴`, the commutator with `n` preserves the subalgebra generated by `𝔴`. -/
theorem commutator_mem_generatedEnveloping {W : LieSubalgebra ℂ L} {n : L}
    (hn : ∀ w ∈ W, ⁅w, n⁆ ∈ W) {y : U} (hy : y ∈ generatedEnveloping W) :
    y * ιU n - ιU n * y ∈ generatedEnveloping W := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [← ι_lie_eq]
    exact ι_mem_generatedEnveloping (hn w hw)
  | algebraMap r =>
    rw [Algebra.commutes, sub_self]
    exact Subalgebra.zero_mem _
  | add x y _ _ hx hy =>
    have h := add_mem hx hy
    rw [show x * ιU n - ιU n * x + (y * ιU n - ιU n * y) = (x + y) * ιU n - ιU n * (x + y) by
      noncomm_ring] at h
    exact h
  | mul x y hx' hy' hx hy =>
    have h := add_mem (mul_mem hx' hy) (mul_mem hx hy')
    rw [show x * (y * ιU n - ιU n * y) + (x * ιU n - ιU n * x) * y =
      x * y * ιU n - ιU n * (x * y) by noncomm_ring] at h
    exact h

/-- If `𝔳 ⊆ 𝔫 + 𝔴` with `[𝔴, 𝔫] ⊆ 𝔴`, then `U_𝔳 𝔳 ⊆ 𝔫 U(𝔤) + U_𝔴 𝔴`. -/
theorem mul_ι_mem_of_generatedEnveloping {V W : LieSubalgebra ℂ L} {N : Submodule ℂ L}
    (hVNW : V.toSubmodule ≤ N ⊔ W.toSubmodule) (hWN : ∀ w ∈ W, ∀ n ∈ N, ⁅w, n⁆ ∈ W)
    {y : U} (hy : y ∈ generatedEnveloping V) {x : L} (hx : x ∈ V) :
    y * ιU x ∈ generatorRightIdeal N ⊔ ArthurDecomposition.rightAugmentation W := by
  set J := generatorRightIdeal N ⊔ ArthurDecomposition.rightAugmentation W with hJ
  have step0 : ∀ x ∈ V, ιU x ∈ J := by
    intro x hx
    obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.mp (hVNW hx)
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · simpa using generator_mul_mem_generatorRightIdeal N hn 1
    · simpa using mem_oppositeSpan (Subalgebra.one_mem _) hw
  have step1 : ∀ j ∈ J, ∀ x ∈ V, j * ιU x ∈ J := by
    intro j hj x hx
    obtain ⟨j₁, hj₁, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hj
    clear hj
    rw [add_mul]
    refine add_mem (Submodule.mem_sup_left (generatorRightIdeal_mul_mem N hj₁ _)) ?_
    obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.mp (hVNW hx)
    induction hj₂ using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y', hy', w', hw', rfl⟩ := hu
      rw [map_add, mul_add]
      refine add_mem ?_ (Submodule.mem_sup_right
        (mem_oppositeSpan (mul_mem hy' (ι_mem_generatedEnveloping hw')) hw))
      have hc := commutator_mem_generatedEnveloping (hWN · · n hn) hy'
      have hl : ⁅w', n⁆ ∈ W := hWN w' hw' n hn
      have e : y' * ιU w' * ιU n = ιU n * (y' * ιU w') + (y' * ιU n - ιU n * y') * ιU w' +
          y' * ιU ⁅w', n⁆ := by
        rw [ι_lie_eq]
        noncomm_ring
      rw [e]
      refine add_mem (add_mem (Submodule.mem_sup_left
        (generator_mul_mem_generatorRightIdeal N hn _)) (Submodule.mem_sup_right
        (mem_oppositeSpan hc hw'))) (Submodule.mem_sup_right (mem_oppositeSpan hy' hl))
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  have step2 : ∀ y ∈ generatedEnveloping V, ∀ j ∈ J, j * y ∈ J := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact fun j hj => step1 j hj x hx
    | algebraMap r =>
      intro j hj
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ hj
    | add a b _ _ ha hb =>
      intro j hj
      rw [mul_add]
      exact add_mem (ha j hj) (hb j hj)
    | mul a b _ _ ha hb =>
      intro j hj
      rw [← mul_assoc]
      exact hb _ (ha j hj)
  have step3 : ∀ y ∈ generatedEnveloping V, ∃ c : ℂ, y - algebraMap ℂ U c ∈ J := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨0, by simpa using step0 x hx⟩
    | algebraMap r => exact ⟨r, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c₁, hc₁⟩ := ha
      obtain ⟨c₂, hc₂⟩ := hb
      refine ⟨c₁ + c₂, ?_⟩
      have e : a + b - algebraMap ℂ U (c₁ + c₂) =
          a - algebraMap ℂ U c₁ + (b - algebraMap ℂ U c₂) := by
        rw [map_add]
        abel
      rw [e]
      exact add_mem hc₁ hc₂
    | mul a b _ hb' ha hb =>
      obtain ⟨c₁, hc₁⟩ := ha
      obtain ⟨c₂, hc₂⟩ := hb
      refine ⟨c₁ * c₂, ?_⟩
      have e : a * b - algebraMap ℂ U (c₁ * c₂) =
          (a - algebraMap ℂ U c₁) * b + c₁ • (b - algebraMap ℂ U c₂) := by
        rw [map_mul, Algebra.smul_def]
        noncomm_ring
      rw [e]
      exact add_mem (step2 b hb' _ hc₁) (Submodule.smul_mem _ c₁ hc₂)
  obtain ⟨c, hc⟩ := step3 y hy
  have e : y * ιU x = (y - algebraMap ℂ U c) * ιU x + c • ιU x := by
    rw [Algebra.smul_def]
    noncomm_ring
  rw [e]
  exact add_mem (step1 _ hc x hx) (Submodule.smul_mem _ c (step0 x hx))

open Classical in
theorem isArthurDecomposition_arthurProjection {P₁ A V : LieSubalgebra ℂ L} {Y : U}
    (h : ∃! s, IsArthurDecomposition P₁ A V Y s) :
    IsArthurDecomposition P₁ A V Y (arthurProjection P₁ A V Y) := by
  unfold arthurProjection
  split
  · rename_i h'
    exact Classical.choose_spec h'.exists
  · rename_i h'
    exact absurd h h'

/-- Comparison of Arthur decompositions: a decomposition along `(𝔭₁, 𝔞, 𝔳)` projects to one along
`(𝔭₁', 𝔞', 𝔳')` when `𝔞' ⊆ 𝔞` has a complement in `𝔞` spanned by an element of `𝔫 ⊆ 𝔭₁'`, `𝔫`
centralizes `𝔞'`, `𝔭₁ ⊆ 𝔭₁'`, `𝔳 ⊆ 𝔫 + 𝔳'` and `[𝔳', 𝔫] ⊆ 𝔳'`. -/
theorem isArthurDecomposition_transfer
    {P₁ A V P₁' A' V' : LieSubalgebra ℂ L} {N : Submodule ℂ L}
    (hA : IsLieAbelian A) (hle : A' ≤ A)
    (hP : P₁.toSubmodule ≤ P₁'.toSubmodule) (hN : N ≤ P₁'.toSubmodule)
    (hAN : ∀ a ∈ A', ∀ n ∈ N, ⁅a, n⁆ = 0)
    (hVNW : V.toSubmodule ≤ N ⊔ V'.toSubmodule) (hWN : ∀ w ∈ V', ∀ n ∈ N, ⁅w, n⁆ ∈ V')
    (vA : A) (hvA : (vA : L) ∈ N) (proj : SymmetricAlgebra ℂ A →ₐ[ℂ] SymmetricAlgebra ℂ A')
    (hproj : ∀ s, ∃ s', s = symInclusion hle (proj s) + SymmetricAlgebra.ι ℂ A vA * s')
    {Y : U} {s : SymmetricAlgebra ℂ A} (hY : IsArthurDecomposition P₁ A V Y s) :
    IsArthurDecomposition P₁' A' V' Y (proj s) := by
  have hA' : IsLieAbelian A' :=
    ⟨fun x y => Subtype.ext (by
      have h0 := trivial_lie_zero A A (LieSubalgebra.inclusion hle x)
        (LieSubalgebra.inclusion hle y)
      simpa using congrArg ((↑) : A → L) h0)⟩
  set K := generatorRightIdeal P₁'.toSubmodule ⊔ oppositeComponent A' V' with hK
  have hNK : generatorRightIdeal N ≤ K := le_trans (generatorRightIdeal_mono hN) le_sup_left
  have key1 : ∀ t : SymmetricAlgebra ℂ A,
      abelianEnveloping A t - abelianEnveloping A' (proj t) ∈ generatorRightIdeal N := by
    intro t
    obtain ⟨t', ht'⟩ := hproj t
    have e : abelianEnveloping A t = abelianEnveloping A
        (symInclusion hle (proj t) + SymmetricAlgebra.ι ℂ A vA * t') := by
      rw [← ht']
    rw [e, map_add, abelianEnveloping_mul hA, abelianEnveloping_ι hA,
      abelianEnveloping_symInclusion, add_sub_cancel_left]
    exact generator_mul_mem_generatorRightIdeal N hvA _
  have key2 : ∀ p : SymmetricAlgebra ℂ A', ∀ j ∈ generatorRightIdeal N ⊔ ArthurDecomposition.rightAugmentation V',
      abelianEnveloping A' p * j ∈ K := by
    intro p j hj
    obtain ⟨j₁, hj₁, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hj
    clear hj
    rw [mul_add]
    refine add_mem (hNK ?_) ?_
    · induction hj₁ using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨n, hn, u', rfl⟩ := hu
        rw [← mul_assoc, (abelianEnveloping_commute hA' (fun a ha => hAN a ha n hn) p).eq,
          mul_assoc]
        exact generator_mul_mem_generatorRightIdeal N hn _
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    · induction hj₂ using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨y', hy', w, hw, rfl⟩ := hu
        rw [← mul_assoc]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨p, y', hy', w, hw, rfl⟩)
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  have key3 : ∀ u ∈ oppositeComponent A V, u ∈ K := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s₁, y, hy, x, hx, rfl⟩ := hz
      have e : abelianEnveloping A s₁ * y * ιU x =
          (abelianEnveloping A s₁ - abelianEnveloping A' (proj s₁)) * (y * ιU x) +
            abelianEnveloping A' (proj s₁) * (y * ιU x) := by
        noncomm_ring
      rw [e]
      exact add_mem (hNK (generatorRightIdeal_mul_mem N (key1 s₁) _))
        (key2 _ _ (mul_ι_mem_of_generatedEnveloping hVNW hWN hy hx))
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ _ ha
  obtain ⟨Y', hY', Y'', hY'', rfl⟩ := hY
  have hmem : Y' + Y'' + abelianEnveloping A s - abelianEnveloping A' (proj s) ∈ K := by
    rw [add_sub_assoc]
    exact add_mem (add_mem (Submodule.mem_sup_left (generatorRightIdeal_mono hP hY'))
      (key3 _ hY'')) (hNK (key1 s))
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZ⟩ := Submodule.mem_sup.mp hmem
  exact ⟨Z₁, hZ₁, Z₂, hZ₂, by rw [hZ, sub_add_cancel]⟩

/-- Splitting `Sym(𝔞) = Sym(𝔞') ⊕ v Sym(𝔞)` along `𝔞 = 𝔞' ⊕ ℂ v`. -/
theorem exists_symInclusion_add {A' A : LieSubalgebra ℂ L} (hle : A' ≤ A) (π : A →ₗ[ℂ] A')
    (c : A →ₗ[ℂ] ℂ) (vA : A) (hπ : ∀ a, a = LieSubalgebra.inclusion hle (π a) + c a • vA)
    (s : SymmetricAlgebra ℂ A) :
    ∃ s', s = symInclusion hle (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ A') ∘ₗ π) s) +
      SymmetricAlgebra.ι ℂ A vA * s' := by
  set P := (symInclusion hle).comp (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ A') ∘ₗ π))
  have hP : ∀ s, P s = symInclusion hle (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ A') ∘ₗ π) s) :=
    fun s => rfl
  simp only [← hP]
  induction s using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨0, by simp⟩
  | ι x =>
    refine ⟨algebraMap ℂ _ (c x), ?_⟩
    have h1 : P (SymmetricAlgebra.ι ℂ A x) = SymmetricAlgebra.ι ℂ A (LieSubalgebra.inclusion hle (π x)) := by
      simp [P, SymmetricAlgebra.lift_ι_apply, symInclusion_ι]
    rw [h1, mul_comm, ← Algebra.smul_def, ← map_smul, ← map_add, ← hπ x]
  | mul a b ha hb =>
    obtain ⟨sa, hsa⟩ := ha
    obtain ⟨sb, hsb⟩ := hb
    refine ⟨sa * P b + P a * sb + SymmetricAlgebra.ι ℂ A vA * sa * sb, ?_⟩
    rw [map_mul]
    conv_lhs => rw [hsa, hsb]
    ring
  | add a b ha hb =>
    obtain ⟨sa, hsa⟩ := ha
    obtain ⟨sb, hsb⟩ := hb
    refine ⟨sa + sb, ?_⟩
    rw [map_add]
    conv_lhs => rw [hsa, hsb]
    ring

end Comparison

end Langlands.Stabilization.Local.Archimedean
