import Langlands.Endoscopy.CoTempered.InitialTensor
import Langlands.Endoscopy.CoTempered.StandardBlockSum

/-! # Initial family shapes as block presentations

`InitialFamilyShape F E χ ρ Δ` is `Parameter.Presents` for the family of blocks
`ρ b |·|^(c/2) ⊠ S_d`, labelled by `(b, c, d)` with a positive Deligne length `d`. This
connects the shapes used for the monodromy factors of the initial case with the
realizations of `CoTempered.StandardParameter` and the block sums of AGIKMS
Corollary C.5.2 in `CoTempered.StandardBlockSum`.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure StandardParameter

universe u w

variable {W : Type w}

/-- The label `(b, c, d)` of a block, with the positive Deligne length `d` read as a natural
number, as in the multisets of `InitialFamilyShape`. -/
abbrev initialLabel (l : W × ℤ × ℕ+) : W × ℤ × ℕ := (l.1, l.2.1, (l.2.2 : ℕ))

theorem initialLabel_injective : Function.Injective (initialLabel (W := W)) := by
  rintro ⟨b, c, d⟩ ⟨b', c', d'⟩ h
  simp only [initialLabel, Prod.mk.injEq, PNat.coe_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- The block `ρ b |·|^(c/2) ⊠ S_d` of the label `l = (b, c, d)`, in the coordinates
`Fin (m b) × Fin d` of `blockEntry`. -/
abbrev shapeBlock {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (l : W × ℤ × ℕ+) (t : weilSubgroup F E × SL₂) :
    Matrix (Fin (m l.1) × Fin l.2.2) (Fin (m l.1) × Fin l.2.2) ℂ :=
  blockEntry F E (ρ l.1) l.2.1 l.2.2 t

variable {F E}

/-- **Initial family shapes are presentations.** For labels with positive Deligne lengths,
`InitialFamilyShape` is the presentation by the blocks `shapeBlock`. -/
theorem initialFamilyShape_iff_presents {M : ℕ} {m : W → ℕ}
    (χ : LRep nonarchimedean (weilSubgroup F E) M)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)) (N : Multiset (W × ℤ × ℕ+)) :
    InitialFamilyShape F E χ ρ (N.map initialLabel) ↔
      Presents (fun l : W × ℤ × ℕ+ => Fin (m l.1) × Fin l.2.2) (shapeBlock F E ρ)
        (fun t => (χ.val t).val) N := by
  constructor
  · rintro ⟨r, b, c, d, e, g, hΔ, hχ⟩
    refine ⟨r, fun i => (b i, c i, d i), ?_, e, g, fun t => hχ t⟩
    refine Multiset.map_injective initialLabel_injective ?_
    rw [hΔ, Multiset.map_map]
    rfl
  · rintro ⟨r, v, hv, e, g, hχ⟩
    refine ⟨r, fun i => (v i).1, fun i => (v i).2.1, fun i => (v i).2.2, e, g, ?_,
      fun t => hχ t⟩
    rw [← hv, Multiset.map_map]
    rfl

/-- Every initial family shape comes from a presentation by the blocks `shapeBlock`. -/
theorem InitialFamilyShape.exists_presents {M : ℕ} {m : W → ℕ}
    {χ : LRep nonarchimedean (weilSubgroup F E) M}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)} {Δ : Multiset (W × ℤ × ℕ)}
    (h : InitialFamilyShape F E χ ρ Δ) :
    ∃ N : Multiset (W × ℤ × ℕ+), Δ = N.map initialLabel ∧
      Presents (fun l : W × ℤ × ℕ+ => Fin (m l.1) × Fin l.2.2) (shapeBlock F E ρ)
        (fun t => (χ.val t).val) N := by
  obtain ⟨r, b, c, d, e, g, hΔ, hχ⟩ := h
  refine ⟨Finset.univ.val.map fun i => (b i, c i, d i), ?_, r, _, rfl, e, g, fun t => hχ t⟩
  rw [hΔ, Multiset.map_map]
  rfl

/-- **Realizations by pairs as presentations.** If each piece `P s`, `s ∈ R`, is conjugate to
the block `B (lab s)` and its conjugate dual to `B (dlab s)`, then `Q` is realized by the pairs
`paired c (R.map P)` if and only if it is presented by `R.map lab + R.map dlab` in the family
`B`. -/
theorem realizes_paired_iff_presents {c : Option (QuadraticWeilLift F E)} {L : Type*}
    {κ : L → Type*} [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    {B : ∀ l, weilSubgroup F E × SL₂ → Matrix (κ l) (κ l) ℂ} {q : ℕ}
    (Q : LRep nonarchimedean (weilSubgroup F E) q) {Δ : Type*} (R : Multiset Δ)
    (P : Δ → Piece F E) (lab dlab : Δ → L)
    (hlab : ∀ s ∈ R, SimConj (pieceValue (P s)) (B (lab s)))
    (hdlab : ∀ s ∈ R, SimConj (pieceValue ⟨(P s).1, reflect c (P s).2⟩) (B (dlab s))) :
    Realizes Q (paired c (R.map P)) ↔
      Presents κ B (fun t => (Q.val t).val) (R.map lab + R.map dlab) := by
  classical
  let g : Δ ⊕ Δ → Piece F E := Sum.elim P fun s => ⟨(P s).1, reflect c (P s).2⟩
  let f : Δ ⊕ Δ → L := Sum.elim lab dlab
  have hg : (R.map Sum.inl + R.map Sum.inr).map g = paired c (R.map P) := by
    simp [g, paired, Multiset.map_add, Multiset.map_map, Function.comp_def]
  have hf : (R.map Sum.inl + R.map Sum.inr).map f = R.map lab + R.map dlab := by
    simp [f, Multiset.map_add, Multiset.map_map, Function.comp_def]
  have hgf : ∀ l ∈ R.map Sum.inl + R.map Sum.inr, SimConj (pieceValue (g l)) (B (f l)) := by
    intro l hl
    rcases Multiset.mem_add.mp hl with hl | hl <;> obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hl
    · exact hlab s hs
    · exact hdlab s hs
  rw [realizes_iff_presents, ← hg, ← hf]
  exact ⟨Presents.map_of_mem g f hgf, Presents.map_of_mem f g fun l hl => (hgf l hl).symm⟩

/-- Realizations by pairs as initial family shapes: the case `B = shapeBlock F E ρ` of
`realizes_paired_iff_presents`. -/
theorem realizes_paired_iff_initialFamilyShape {c : Option (QuadraticWeilLift F E)} {M : ℕ}
    {m : W → ℕ} (Q : LRep nonarchimedean (weilSubgroup F E) M)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)) {Δ : Type*} (R : Multiset Δ)
    (P : Δ → Piece F E) (lab dlab : Δ → W × ℤ × ℕ+)
    (hlab : ∀ s ∈ R, SimConj (pieceValue (P s)) (shapeBlock F E ρ (lab s)))
    (hdlab : ∀ s ∈ R,
      SimConj (pieceValue ⟨(P s).1, reflect c (P s).2⟩) (shapeBlock F E ρ (dlab s))) :
    Realizes Q (paired c (R.map P)) ↔
      InitialFamilyShape F E Q ρ ((R.map lab + R.map dlab).map initialLabel) :=
  (realizes_paired_iff_presents Q R P lab dlab hlab hdlab).trans
    (initialFamilyShape_iff_presents Q ρ _).symm

/-- Realizations by `k` copies of a piece `x` and of its conjugate dual as initial family
shapes with `k` copies of each of two labels. -/
theorem realizes_replicate_iff_initialFamilyShape {c : Option (QuadraticWeilLift F E)}
    {M : ℕ} {m : W → ℕ} (Q : LRep nonarchimedean (weilSubgroup F E) M)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)) (k : ℕ) (x : Piece F E)
    (l l' : W × ℤ × ℕ+) (hl : SimConj (pieceValue x) (shapeBlock F E ρ l))
    (hl' : SimConj (pieceValue ⟨x.1, reflect c x.2⟩) (shapeBlock F E ρ l')) :
    Realizes Q (paired c (Multiset.replicate k x)) ↔
      InitialFamilyShape F E Q ρ
        (Multiset.replicate k (initialLabel l) + Multiset.replicate k (initialLabel l')) := by
  have h := realizes_paired_iff_initialFamilyShape Q ρ (Multiset.replicate k ()) (fun _ => x)
    (fun _ => l) (fun _ => l') (fun _ _ => hl) (fun _ _ => hl')
  simp only [Multiset.map_replicate, Multiset.map_add] at h
  exact h

section NegativeString
variable {Δ T : Type*} {seg : ℕ → Δ} {s : ℕ} {k : ℕ → ℕ} {S S' : Multiset Δ} {τ τ' : T}
  {n n' q : ℕ}

/-- **AGIKMS Corollary C.5.2, case (b) pattern, with an initial family shape for `Q`.** As
`isBlockSum_single`, with `Q` given by `k 0` blocks of each of the labels `l` and `l'`, to
which the piece of `seg 0` and its conjugate dual are conjugate. -/
theorem isBlockSum_single_of_initialFamilyShape {c : Option (QuadraticWeilLift F E)}
    {m : W → ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'} {Q : LRep nonarchimedean (weilSubgroup F E) q}
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (H : ECR.NegativeStringResult seg s k S S' τ τ') (hs : s = 0) (P : Δ → Piece F E)
    {x x' : Piece F E} (hx : SimConj (pieceValue x) (pieceValue x'))
    (hφ : Realizes φ (x ::ₘ paired c (S.map P))) (hφ' : Realizes φ' (x' ::ₘ paired c (S'.map P)))
    (l l' : W × ℤ × ℕ+) (hl : SimConj (pieceValue (P (seg 0))) (shapeBlock F E ρ l))
    (hl' : SimConj (pieceValue ⟨(P (seg 0)).1, reflect c (P (seg 0)).2⟩) (shapeBlock F E ρ l'))
    (hQ : InitialFamilyShape F E Q ρ
      (Multiset.replicate (k 0) (initialLabel l) + Multiset.replicate (k 0) (initialLabel l'))) :
    IsBlockSum φ φ' Q :=
  isBlockSum_single H hs P hx hφ hφ'
    ((realizes_replicate_iff_initialFamilyShape Q ρ _ _ l l' hl hl').mpr hQ)

/-- **AGIKMS Corollary C.5.2, pattern of cases (a) and (c), with an initial family shape for
`Q`.** As `isBlockSum_one_after_first`, with `Q` given by the labels `lab` and `dlab` of the
removed segments `R = (k 0 - 1) · seg 0 + seg s` and of their conjugate duals. -/
theorem isBlockSum_one_after_first_of_initialFamilyShape {c : Option (QuadraticWeilLift F E)}
    {m : W → ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'} {Q : LRep nonarchimedean (weilSubgroup F E) q}
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (H : ECR.NegativeStringResult seg s k S S' τ τ') (hk : ∀ i, 0 < i → i ≤ s → k i = 1)
    (P : Δ → Piece F E) {x x' : Piece F E} (hx : SimConj (pieceValue x) (pieceValue x'))
    (hφ : Realizes φ (x ::ₘ paired c (S.map P))) (hφ' : Realizes φ' (x' ::ₘ paired c (S'.map P)))
    (lab dlab : Δ → W × ℤ × ℕ+)
    (hlab : ∀ d ∈ Multiset.replicate (k 0 - 1) (seg 0) + {seg s},
      SimConj (pieceValue (P d)) (shapeBlock F E ρ (lab d)))
    (hdlab : ∀ d ∈ Multiset.replicate (k 0 - 1) (seg 0) + {seg s},
      SimConj (pieceValue ⟨(P d).1, reflect c (P d).2⟩) (shapeBlock F E ρ (dlab d)))
    (hQ : InitialFamilyShape F E Q ρ
      (((Multiset.replicate (k 0 - 1) (seg 0) + {seg s}).map lab +
        (Multiset.replicate (k 0 - 1) (seg 0) + {seg s}).map dlab).map initialLabel)) :
    IsBlockSum φ φ' Q := by
  have h := (realizes_paired_iff_initialFamilyShape Q ρ _ P lab dlab hlab hdlab).mpr hQ
  rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton] at h
  exact isBlockSum_one_after_first H hk P hx hφ hφ' h

/-- **AGIKMS Corollary C.5.2 for initial family shapes of the larger parameter.** If `φ'` has
the initial family shape `Δ'`, and each removed segment `d ∈ negativeSegments seg s k` and its
conjugate dual are conjugate to the blocks of the labels `lab d` and `dlab d`, then `φ` has the
shape `Δ'` plus these labels. -/
theorem initialFamilyShape_of_negativeString {c : Option (QuadraticWeilLift F E)}
    {m : W → ℕ} {φ : LRep nonarchimedean (weilSubgroup F E) n}
    {φ' : LRep nonarchimedean (weilSubgroup F E) n'}
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (H : ECR.NegativeStringResult seg s k S S' τ τ') (P : Δ → Piece F E)
    (lab dlab : Δ → W × ℤ × ℕ+)
    (hlab : ∀ d ∈ ECR.negativeSegments seg s k,
      SimConj (pieceValue (P d)) (shapeBlock F E ρ (lab d)))
    (hdlab : ∀ d ∈ ECR.negativeSegments seg s k,
      SimConj (pieceValue ⟨(P d).1, reflect c (P d).2⟩) (shapeBlock F E ρ (dlab d)))
    {x x' : Piece F E} (hx : SimConj (pieceValue x) (pieceValue x'))
    (hφ : Realizes φ (x ::ₘ paired c (S.map P))) (hφ' : Realizes φ' (x' ::ₘ paired c (S'.map P)))
    {Δ' : Multiset (W × ℤ × ℕ)} (hφ'Δ : InitialFamilyShape F E φ' ρ Δ') :
    InitialFamilyShape F E φ ρ (Δ' + ((ECR.negativeSegments seg s k).map lab +
      (ECR.negativeSegments seg s k).map dlab).map initialLabel) := by
  obtain ⟨N', rfl, hN'⟩ := hφ'Δ.exists_presents
  rw [← Multiset.map_add]
  exact (initialFamilyShape_iff_presents φ ρ _).mpr
    (presents_of_negativeString H P lab dlab hlab hdlab hx hφ hφ' hN')

end NegativeString

end Langlands.Endoscopy.CoTempered
