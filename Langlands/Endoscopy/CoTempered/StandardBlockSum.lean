import Langlands.Endoscopy.CoTempered.StandardParameter
import Langlands.Endoscopy.Parameter.BlockConjugacy
import Langlands.Endoscopy.Parameter.DirectSumL
import Langlands.Endoscopy.ECR.NegativeString

/-! # Block sums of ordinary parameters from standard data (AGIKMS Corollary C.5.2) -/

noncomputable section

namespace Langlands.Endoscopy.Parameter
open Matrix

variable {k : LocalKind} {W : Type*} [Group W] [TopologicalSpace W] {N N₁ N₂ : ℕ}

/-- The degree of a block sum is the sum of the degrees. -/
theorem IsBlockSum.degree_eq {φ : LRep k W N} {φ₁ : LRep k W N₁} {φ₂ : LRep k W N₂}
    (h : IsBlockSum φ φ₁ φ₂) : N = N₁ + N₂ := by
  obtain ⟨e, -, -⟩ := h
  simpa using (Fintype.card_congr e).symm

/-- A parameter is the block sum of itself and a parameter of degree zero. -/
theorem IsBlockSum.self_zero (φ : LRep k W N) (Q : LRep k W 0) : IsBlockSum φ φ Q := by
  rw [isBlockSum_iff_simConj]
  refine ⟨Equiv.sumEmpty (Fin N) (Fin 0), 1, fun x => ?_⟩
  rw [Units.val_one, one_mul, mul_one, eq_reindex_iff]
  rintro (i | i) (j | j)
  · simp
  · exact j.elim0
  · exact i.elim0
  · exact i.elim0

section Presents
variable {X : Type*} {m : Type*} [Fintype m] [DecidableEq m] {L : Type*} {κ : L → Type*}
  [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)] {B : ∀ l, X → Matrix (κ l) (κ l) ℂ}

omit [Fintype m] [DecidableEq m] [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)] in
/-- Every multiset has an enumeration by some `Fin r`. -/
theorem exists_fin_enum (M : Multiset L) :
    ∃ (r : ℕ) (v : Fin r → L), Finset.univ.val.map v = M := by
  induction M using Quotient.inductionOn with
  | h l => exact ⟨l.length, l.get, by simp⟩

/-- Every multiset presents the block-diagonal sum over one of its enumerations. -/
theorem Presents.exists_blockDiagonal (M : Multiset L) :
    ∃ (r : ℕ) (v : Fin r → L), Presents κ B (fun t => blockDiagonal' fun i => B (v i) t) M := by
  obtain ⟨r, v, hv⟩ := exists_fin_enum M
  exact ⟨r, v, r, v, hv, SimConj.refl _⟩

/-- A block of a presentation may be replaced by a simultaneously conjugate block. -/
theorem Presents.cons_congr [DecidableEq L] {A : X → Matrix m m ℂ} {x x' : L} {M : Multiset L}
    (hx : SimConj (B x) (B x')) (h : Presents κ B A (x' ::ₘ M)) : Presents κ B A (x ::ₘ M) := by
  obtain ⟨r, v, hC⟩ := Presents.exists_blockDiagonal (κ := κ) (B := B) M
  have h' : Presents κ B (fun t => fromBlocks (B x' t) 0 0 (blockDiagonal' fun i => B (v i) t))
      (x' ::ₘ M) := by
    rw [← Multiset.singleton_add]
    exact (Presents.single x').add hC
  have hx' : Presents κ B (fun t => fromBlocks (B x t) 0 0 (blockDiagonal' fun i => B (v i) t))
      (x ::ₘ M) := by
    rw [← Multiset.singleton_add]
    exact (Presents.single x).add hC
  exact hx'.congr ((h.unique h').trans (hx.symm.fromBlocks (SimConj.refl _)))

/-- Change of the family of blocks for a multiset of labels pushed forward along `g`, using
conjugacies only for the labels that occur. -/
theorem Presents.map_of_mem [DecidableEq L] {L' : Type*} {κ' : L' → Type*}
    [∀ l, Fintype (κ' l)] [∀ l, DecidableEq (κ' l)] {B' : ∀ l, X → Matrix (κ' l) (κ' l) ℂ}
    {L₀ : Type*} {A : X → Matrix m m ℂ} {R : Multiset L₀} (g : L₀ → L) (f : L₀ → L')
    (hgf : ∀ l ∈ R, SimConj (B (g l)) (B' (f l))) (h : Presents κ B A (R.map g)) :
    Presents κ' B' A (R.map f) := by
  obtain ⟨r, w, hw, hA⟩ := h
  obtain ⟨r', v, hv⟩ := exists_fin_enum R
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq (fun i => g (v i)) w
    (by rw [hw, ← hv, Multiset.map_map]; rfl)
  have hw' : w = fun j => g (v (σ.symm j)) := by
    funext j
    rw [← hσ (σ.symm j), Equiv.apply_symm_apply]
  subst hw'
  have hmem : ∀ i, v i ∈ R := fun i => hv ▸ Multiset.mem_map_of_mem v (Finset.mem_univ_val i)
  refine ⟨r', fun i => f (v i), by rw [← hv, Multiset.map_map]; rfl, ?_⟩
  exact (hA.trans (SimConj.blockDiagonal'_comp σ.symm fun i => B (g (v i))).symm).trans
    (SimConj.blockDiagonal' fun i => hgf (v i) (hmem i))

/-- **Transfer of a presentation to another family of blocks.** Suppose `A` is presented by
`M₁ + R.map g` and `A₁` by `M₁` in the family `B`, and `A₁` is presented by `N₁` in the family
`B'`. If each block `B (g l)`, `l ∈ R`, is conjugate to `B' (f l)`, then `A` is presented by
`N₁ + R.map f` in the family `B'`. -/
theorem Presents.transfer [DecidableEq L] {L' : Type*} {κ' : L' → Type*}
    [∀ l, Fintype (κ' l)] [∀ l, DecidableEq (κ' l)] {B' : ∀ l, X → Matrix (κ' l) (κ' l) ℂ}
    {L₀ : Type*} {m₁ : Type*} [Fintype m₁] [DecidableEq m₁] {A : X → Matrix m m ℂ}
    {A₁ : X → Matrix m₁ m₁ ℂ} {M₁ : Multiset L} {N₁ : Multiset L'} {R : Multiset L₀}
    (g : L₀ → L) (f : L₀ → L') (hgf : ∀ l ∈ R, SimConj (B (g l)) (B' (f l)))
    (h : Presents κ B A (M₁ + R.map g)) (h₁ : Presents κ B A₁ M₁)
    (h₁' : Presents κ' B' A₁ N₁) : Presents κ' B' A (N₁ + R.map f) := by
  obtain ⟨r, v, hv⟩ := exists_fin_enum R
  have hC : Presents κ B (fun t => blockDiagonal' fun i => B (g (v i)) t) (R.map g) :=
    ⟨r, fun i => g (v i), by rw [← hv, Multiset.map_map]; rfl, SimConj.refl _⟩
  exact (h₁'.add (Presents.map_of_mem g f hgf hC)).congr (h.blockSum h₁ hC)

end Presents

end Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure

universe u
namespace StandardParameter

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The values of a piece, as matrices. -/
abbrev pieceValue (x : Piece F E) (t : weilSubgroup F E × SL₂) : Matrix (Fin x.1) (Fin x.1) ℂ :=
  (x.2.val t).val

/-- `Realizes` is a presentation by the pieces of a multiset. -/
theorem realizes_iff_presents {n : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (M : Multiset (Piece F E)) :
    Realizes φ M ↔ Presents (fun x : Piece F E => Fin x.1) pieceValue
      (fun t => (φ.val t).val) M :=
  Iff.rfl

/-- Pieces with the same L-parameter class have simultaneously conjugate values. -/
theorem pieceValue_simConj {a : ℕ} {τ τ' : LRep nonarchimedean (weilSubgroup F E) a}
    (h : lClassOf τ = lClassOf τ') : SimConj (pieceValue ⟨a, τ⟩) (pieceValue ⟨a, τ'⟩) :=
  (lClassOf_eq_iff_simConj τ τ').mp h

variable (c : Option (QuadraticWeilLift F E))

theorem paired_add (M M' : Multiset (Piece F E)) :
    paired c (M + M') = paired c M + paired c M' := by
  simp only [paired, Multiset.map_add]
  exact add_add_add_comm _ _ _ _

theorem paired_zero : paired c (0 : Multiset (Piece F E)) = 0 := by
  simp [paired]

/-- Pairing with the conjugate duals doubles the degree. -/
theorem degree_paired (M : Multiset (Piece F E)) :
    ((paired c M).map Sigma.fst).sum = 2 * (M.map Sigma.fst).sum := by
  simp [paired, Multiset.map_map, two_mul]

variable {c}

/-- The degree of a realized parameter is the total degree of the pieces. -/
theorem Realizes.degree_eq {n : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {M : Multiset (Piece F E)} (h : Realizes φ M) : n = (M.map Sigma.fst).sum := by
  have := ((realizes_iff_presents φ M).mp h).card_eq
  simpa using this

/-- The character of a realized parameter is the sum of the characters of the pieces. -/
theorem Realizes.character_eq {n : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {M : Multiset (Piece F E)} (h : Realizes φ M) (t : weilSubgroup F E × SL₂) :
    character φ t = (M.map fun x => character x.2 t).sum :=
  ((realizes_iff_presents φ M).mp h).trace_eq t

/-- **Block sums from standard data.** If `φ` is realized by a tail `x` and the pairs of
`M = M' + R`, `φ'` by a conjugate tail `x'` and the pairs of `M'`, and `Q` by the pairs of `R`,
then `φ` is the block sum of `φ'` and `Q`. -/
theorem Realizes.isBlockSum {n n' q : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'} {Q : LRep nonarchimedean (weilSubgroup F E) q}
    {x x' : Piece F E} {M M' R : Multiset (Piece F E)}
    (hx : SimConj (pieceValue x) (pieceValue x')) (hM : M = M' + R)
    (hφ : Realizes φ (x ::ₘ paired c M)) (hφ' : Realizes φ' (x' ::ₘ paired c M'))
    (hQ : Realizes Q (paired c R)) : IsBlockSum φ φ' Q := by
  classical
  rw [isBlockSum_iff_simConj]
  rw [realizes_iff_presents] at hφ hφ' hQ
  have h' := hφ'.cons_congr hx
  have e : x ::ₘ paired c M = (x ::ₘ paired c M') + paired c R := by
    rw [hM, paired_add, Multiset.cons_add]
  rw [e] at hφ
  exact hφ.blockSum h' hQ

/-- A parameter of degree zero is realized by the empty multiset. -/
theorem realizes_zero (Q : LRep nonarchimedean (weilSubgroup F E) 0) : Realizes Q 0 :=
  (realizes_iff_presents Q 0).mpr (Presents.zero _)

/-- Block sums from realizations of the sum and of the two summands. -/
theorem Realizes.isBlockSum_of_add {n n' q : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'} {Q : LRep nonarchimedean (weilSubgroup F E) q}
    {M₁ M₂ : Multiset (Piece F E)} (hφ : Realizes φ (M₁ + M₂)) (hφ' : Realizes φ' M₁)
    (hQ : Realizes Q M₂) : IsBlockSum φ φ' Q := by
  classical
  rw [isBlockSum_iff_simConj]
  rw [realizes_iff_presents] at hφ hφ' hQ
  exact hφ.blockSum hφ' hQ

/-- The case of an empty added term: the summand `Q` has degree zero. -/
theorem Realizes.isBlockSum_zero {n n' : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'} {x x' : Piece F E} {M : Multiset (Piece F E)}
    (hx : SimConj (pieceValue x) (pieceValue x')) (hφ : Realizes φ (x ::ₘ paired c M))
    (hφ' : Realizes φ' (x' ::ₘ paired c M)) (Q : LRep nonarchimedean (weilSubgroup F E) 0) :
    IsBlockSum φ φ' Q :=
  Realizes.isBlockSum hx (add_zero M).symm hφ hφ' (by rw [paired_zero]; exact realizes_zero Q)

/-- Under `DirectSumLStatement`, every multiset of pieces is realized by an L-parameter. -/
theorem exists_realizes (hD : DirectSumLStatement.{u}) (M : Multiset (Piece F E)) :
    ∃ (q : ℕ) (Q : LRep nonarchimedean (weilSubgroup F E) q), Realizes Q M := by
  obtain ⟨r, v, hv⟩ := exists_fin_enum M
  obtain ⟨Q, hQ⟩ := hD (fun i => (v i).2) (Fintype.equivFin _)
  exact ⟨_, Q, r, v, hv, Fintype.equivFin _, 1, fun t => by simp [hQ t]⟩

/-- **Presentation of the larger parameter by another family of blocks.** Let `φ` be realized by
a tail `x` and the pairs of the segments `M = M' + R`, and `φ'` by a conjugate tail and the pairs
of `M'`. If `φ'` is presented by `N'` in a family `B'`, and for every `s ∈ R` the piece `P s`
and its conjugate dual are conjugate to the blocks `B' (lab s)` and `B' (dlab s)`, then `φ` is
presented by `N' + R.map lab + R.map dlab` in the family `B'`. -/
theorem Realizes.presents_add {Δ L' : Type*} {κ' : L' → Type*} [∀ l, Fintype (κ' l)]
    [∀ l, DecidableEq (κ' l)] {B' : ∀ l, weilSubgroup F E × SL₂ → Matrix (κ' l) (κ' l) ℂ}
    {n n' : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'} {x x' : Piece F E} {M M' R : Multiset Δ}
    {N' : Multiset L'} (P : Δ → Piece F E) (lab dlab : Δ → L')
    (hlab : ∀ s ∈ R, SimConj (pieceValue (P s)) (B' (lab s)))
    (hdlab : ∀ s ∈ R, SimConj (pieceValue ⟨(P s).1, reflect c (P s).2⟩) (B' (dlab s)))
    (hx : SimConj (pieceValue x) (pieceValue x')) (hM : M = M' + R)
    (hφ : Realizes φ (x ::ₘ paired c (M.map P)))
    (hφ' : Realizes φ' (x' ::ₘ paired c (M'.map P)))
    (hφ'B : Presents κ' B' (fun t => (φ'.val t).val) N') :
    Presents κ' B' (fun t => (φ.val t).val) (N' + (R.map lab + R.map dlab)) := by
  classical
  rw [realizes_iff_presents] at hφ hφ'
  have h₁ := hφ'.cons_congr hx
  let g : Δ ⊕ Δ → Piece F E := Sum.elim P fun s => ⟨(P s).1, reflect c (P s).2⟩
  let f : Δ ⊕ Δ → L' := Sum.elim lab dlab
  have hg : (R.map Sum.inl + R.map Sum.inr).map g = paired c (R.map P) := by
    simp [g, paired, Multiset.map_add, Multiset.map_map, Function.comp_def]
  have hf : (R.map Sum.inl + R.map Sum.inr).map f = R.map lab + R.map dlab := by
    simp [f, Multiset.map_add, Multiset.map_map, Function.comp_def]
  have hgf : ∀ l ∈ R.map Sum.inl + R.map Sum.inr, SimConj (pieceValue (g l)) (B' (f l)) := by
    intro l hl
    rcases Multiset.mem_add.mp hl with hl | hl <;> obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hl
    · exact hlab s hs
    · exact hdlab s hs
  have e : x ::ₘ paired c (M.map P) =
      (x ::ₘ paired c (M'.map P)) + (R.map Sum.inl + R.map Sum.inr).map g := by
    rw [hg, hM, Multiset.map_add, paired_add, Multiset.cons_add]
  rw [e] at hφ
  rw [← hf]
  exact Presents.transfer g f hgf hφ h₁ hφ'B

/-! ### The maximal negative Jacquet string -/

section NegativeString
variable {Δ : Type*} {seg : ℕ → Δ} {s : ℕ} {k : ℕ → ℕ} {m m' : Multiset Δ}
  {n n' q : ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
  {φ' : LRep nonarchimedean (weilSubgroup F E) n'} {Q : LRep nonarchimedean (weilSubgroup F E) q}

/-- **AGIKMS Corollary C.5.2**, block-sum form. Let the standard data `(m, τ)` and `(m', τ')`
be related by a maximal string of negative derivatives as in `ECR.NegativeStringResult`, and
let `P` give the L-parameter of each segment. If `φ` and `φ'` are the ordinary parameters of the
two standard data, realized with the conjugate duals of the segments, and `Q` is realized by
the pairs of the removed segments `negativeSegments seg s k`, then `φ ≅ φ' ⊕ Q`. -/
theorem isBlockSum_of_negativeString {τ τ' : Piece F E}
    (H : ECR.NegativeStringResult seg s k m m' τ τ') (P : Δ → Piece F E)
    (hφ : Realizes φ (τ ::ₘ paired c (m.map P))) (hφ' : Realizes φ' (τ' ::ₘ paired c (m'.map P)))
    (hQ : Realizes Q (paired c ((ECR.negativeSegments seg s k).map P))) : IsBlockSum φ φ' Q :=
  Realizes.isBlockSum (by rw [H.tail]; exact SimConj.refl _)
    (by rw [H.segments, Multiset.map_add]) hφ hφ' hQ

/-- Corollary C.5.2 with tails given as L-parameters of the same class. -/
theorem isBlockSum_of_negativeString_lClass {a : ℕ}
    {τ τ' : LClass nonarchimedean (weilSubgroup F E) a}
    (H : ECR.NegativeStringResult seg s k m m' τ τ') (P : Δ → Piece F E)
    {t t' : LRep nonarchimedean (weilSubgroup F E) a} (ht : lClassOf t = τ)
    (ht' : lClassOf t' = τ')
    (hφ : Realizes φ (⟨a, t⟩ ::ₘ paired c (m.map P)))
    (hφ' : Realizes φ' (⟨a, t'⟩ ::ₘ paired c (m'.map P)))
    (hQ : Realizes Q (paired c ((ECR.negativeSegments seg s k).map P))) : IsBlockSum φ φ' Q :=
  Realizes.isBlockSum (pieceValue_simConj (by rw [ht, ht', H.tail]))
    (by rw [H.segments, Multiset.map_add]) hφ hφ' hQ

/-- Corollary C.5.2 in the form of a presentation of the larger parameter by another family
of blocks, from a presentation of the smaller one and blockwise conjugacies for the removed
segments and their conjugate duals. -/
theorem presents_of_negativeString {T : Type*} {τ τ' : T} {L' : Type*} {κ' : L' → Type*}
    [∀ l, Fintype (κ' l)] [∀ l, DecidableEq (κ' l)]
    {B' : ∀ l, weilSubgroup F E × SL₂ → Matrix (κ' l) (κ' l) ℂ} {N' : Multiset L'}
    (H : ECR.NegativeStringResult seg s k m m' τ τ') (P : Δ → Piece F E) (lab dlab : Δ → L')
    (hlab : ∀ d ∈ ECR.negativeSegments seg s k, SimConj (pieceValue (P d)) (B' (lab d)))
    (hdlab : ∀ d ∈ ECR.negativeSegments seg s k,
      SimConj (pieceValue ⟨(P d).1, reflect c (P d).2⟩) (B' (dlab d)))
    {x x' : Piece F E} (hx : SimConj (pieceValue x) (pieceValue x'))
    (hφ : Realizes φ (x ::ₘ paired c (m.map P))) (hφ' : Realizes φ' (x' ::ₘ paired c (m'.map P)))
    (hφ'B : Presents κ' B' (fun t => (φ'.val t).val) N') :
    Presents κ' B' (fun t => (φ.val t).val)
      (N' + ((ECR.negativeSegments seg s k).map lab + (ECR.negativeSegments seg s k).map dlab)) :=
  Realizes.presents_add P lab dlab hlab hdlab hx H.segments hφ hφ' hφ'B

/-- The degree drops by twice the degree of the removed segments. -/
theorem degree_of_negativeString (h : IsBlockSum φ φ' Q) (P : Δ → Piece F E)
    (hQ : Realizes Q (paired c ((ECR.negativeSegments seg s k).map P))) :
    n = n' + 2 * (((ECR.negativeSegments seg s k).map P).map Sigma.fst).sum := by
  rw [h.degree_eq, hQ.degree_eq, degree_paired]

/-- Pattern of case (b): only the first derivative is taken (`s = 0`), and `Q` consists of
`k 0` pairs of the piece of `seg 0`. -/
theorem isBlockSum_single {T : Type*} {τ τ' : T} (H : ECR.NegativeStringResult seg s k m m' τ τ')
    (hs : s = 0) (P : Δ → Piece F E) {x x' : Piece F E}
    (hx : SimConj (pieceValue x) (pieceValue x'))
    (hφ : Realizes φ (x ::ₘ paired c (m.map P))) (hφ' : Realizes φ' (x' ::ₘ paired c (m'.map P)))
    (hQ : Realizes Q (paired c (Multiset.replicate (k 0) (P (seg 0))))) : IsBlockSum φ φ' Q :=
  Realizes.isBlockSum hx (by rw [H.single hs, Multiset.map_add, Multiset.map_replicate]) hφ hφ' hQ

/-- Pattern of cases (a) and (c): every order after the first is one, and `Q` consists of
`k 0 - 1` pairs of the piece of `seg 0` and one pair of the piece of the long segment `seg s`
(also when `s = 0`, where the two coincide). -/
theorem isBlockSum_one_after_first {T : Type*} {τ τ' : T}
    (H : ECR.NegativeStringResult seg s k m m' τ τ')
    (hk : ∀ i, 0 < i → i ≤ s → k i = 1) (P : Δ → Piece F E) {x x' : Piece F E}
    (hx : SimConj (pieceValue x) (pieceValue x'))
    (hφ : Realizes φ (x ::ₘ paired c (m.map P))) (hφ' : Realizes φ' (x' ::ₘ paired c (m'.map P)))
    (hQ : Realizes Q (paired c (Multiset.replicate (k 0 - 1) (P (seg 0)) + {P (seg s)}))) :
    IsBlockSum φ φ' Q :=
  Realizes.isBlockSum hx (by
    rw [H.one_after_first hk, Multiset.map_add, Multiset.map_add, Multiset.map_replicate,
      Multiset.map_singleton]) hφ hφ' hQ

end NegativeString

end StandardParameter

end Langlands.Endoscopy.CoTempered
