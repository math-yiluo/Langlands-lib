import Langlands.Covering.KazhdanPatterson.CoverRootCombinatorics
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Geometric.BruhatDescent
import Langlands.AllField.Representation.Geometric.PadicParabolicBruhatProof

/-! # Minimal permutations and the standard Levis of `GL_r` indexed by simple roots -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Geometric (blockIndex IsMinimalRepresentative)

section Blocks

variable {r : ℕ}

/-- The block of a coordinate for the standard block shape with Levi roots `I`. -/
abbrev kpBlock (I : Finset (Fin (r - 1))) (a : Fin r) : Fin (kpRootShape r I).length :=
  blockIndex (kpRootShape r I) a

theorem kpBlock_monotone (I : Finset (Fin (r - 1))) : Monotone (kpBlock I) :=
  Geometric.blockIndex_monotone _

/-- Two ordered coordinates lie in one block exactly when every simple root between
them belongs to `I`. -/
theorem kpBlock_eq_iff_of_le (I : Finset (Fin (r - 1))) {a b : Fin r} (hab : a ≤ b) :
    kpBlock I a = kpBlock I b ↔
      ∀ c : Fin (r - 1), a.val ≤ c.val → c.val < b.val → c ∈ I := by
  rw [kpBlock, Geometric.blockIndex_eq_iff_cut_sides, kpRootShape_cuts]
  have hab' : a.val ≤ b.val := hab
  constructor
  · intro h c hac hcb
    by_contra hc
    have := (h c (Finset.mem_compl.mpr hc)).mp hac
    omega
  · intro h c hc
    have hcI : c ∉ I := Finset.mem_compl.mp hc
    constructor
    · intro hac
      by_contra hbc
      exact hcI (h c hac (by omega))
    · intro hbc
      omega

/-- Adjacent coordinates lie in one block exactly at a root of `I`. -/
theorem kpBlock_root_eq_iff (I : Finset (Fin (r - 1))) (c : Fin (r - 1)) :
    kpBlock I (rootLow c) = kpBlock I (rootHigh c) ↔ c ∈ I := by
  rw [kpBlock_eq_iff_of_le I (show rootLow c ≤ rootHigh c from
    Fin.le_def.mpr (Nat.le_succ _))]
  constructor
  · intro h
    exact h c le_rfl (Nat.lt_succ_self _)
  · intro h c' h1 h2
    have : c' = c := Fin.ext (by change c.val ≤ c'.val at h1; change c'.val < c.val + 1 at h2; omega)
    exact this ▸ h

theorem kpBlock_eq_symm (I : Finset (Fin (r - 1))) {a b : Fin r} :
    kpBlock I a = kpBlock I b ↔ kpBlock I b = kpBlock I a := eq_comm

/-- A coordinate between two coordinates of one block lies in that block. -/
theorem kpBlock_eq_of_between (I : Finset (Fin (r - 1))) {a x b : Fin r} (hax : a ≤ x)
    (hxb : x ≤ b) (h : kpBlock I a = kpBlock I b) : kpBlock I a = kpBlock I x := by
  apply le_antisymm (kpBlock_monotone I hax)
  rw [h]
  exact kpBlock_monotone I hxb

/-- Fewer roots give finer blocks. -/
theorem kpBlock_eq_of_subset {I J : Finset (Fin (r - 1))} (hJI : J ⊆ I) {a b : Fin r}
    (h : kpBlock J a = kpBlock J b) : kpBlock I a = kpBlock I b :=
  Aubert.blockIndex_eq_of_cuts_subset (kpRootShape_cuts_subset hJI) h

theorem kpBlock_lt_of_lt_of_ne (I : Finset (Fin (r - 1))) {a b : Fin r} (hab : a < b)
    (hne : kpBlock I a ≠ kpBlock I b) : kpBlock I a < kpBlock I b :=
  lt_of_le_of_ne (kpBlock_monotone I hab.le) hne

theorem lt_of_kpBlock_lt (I : Finset (Fin (r - 1))) {a b : Fin r}
    (h : kpBlock I a < kpBlock I b) : a < b := by
  by_contra hn
  exact (not_le_of_gt h) (kpBlock_monotone I (le_of_not_gt hn))

/-- Blocks of a refinement: if `a, b` lie in one `I`-block and every root `c` between
them inside that block satisfies `p`, then they lie in one block of the roots of `I`
satisfying `p`. -/
theorem kpBlock_eq_filter_of_chain (I : Finset (Fin (r - 1))) (p : Fin (r - 1) → Prop)
    [DecidablePred p] {a b : Fin r} (hab : a ≤ b)
    (h : ∀ c : Fin (r - 1), a.val ≤ c.val → c.val < b.val → c ∈ I ∧ p c) :
    kpBlock (I.filter p) a = kpBlock (I.filter p) b := by
  rw [kpBlock_eq_iff_of_le _ hab]
  intro c h1 h2
  exact Finset.mem_filter.mpr (h c h1 h2)

end Blocks

section Membership

variable {r : ℕ} {R : Type*} [CommRing R]

theorem mem_kpLevi_iff (I : Finset (Fin (r - 1))) (g : GeneralLinear r R) :
    g ∈ (kpRootShape r I).leviSubgroup R ↔
      ∀ a b : Fin r, kpBlock I a ≠ kpBlock I b → g a b = 0 :=
  mem_leviSubgroup_iff_blockIndex _ R g

theorem mem_kpParabolic_iff (I : Finset (Fin (r - 1))) (g : GeneralLinear r R) :
    g ∈ (kpRootShape r I).parabolic R ↔
      ∀ a b : Fin r, kpBlock I b < kpBlock I a → g a b = 0 :=
  Geometric.mem_parabolic_iff_blockIndex R _ g

theorem mem_kpUnipotent_iff (I : Finset (Fin (r - 1))) (g : GeneralLinear r R) :
    g ∈ (kpRootShape r I).unipotentSubgroup R ↔
      ∀ a b : Fin r, kpBlock I b ≤ kpBlock I a → g a b = if a = b then 1 else 0 :=
  Aubert.mem_unipotentSubgroup_iff_blockIndex _ g

theorem permutation_inv_conj_entry (w : Equiv.Perm (Fin r)) (g : GeneralLinear r R)
    (a b : Fin r) :
    ((permutation r R w)⁻¹ * g * permutation r R w) a b = g (w a) (w b) := by
  have h := GeneralLinear.permutation_conjugate_entry r R w⁻¹ g a b
  simpa only [map_inv, inv_inv] using h

theorem permutation_conj_entry (w : Equiv.Perm (Fin r)) (g : GeneralLinear r R)
    (a b : Fin r) :
    (permutation r R w * g * (permutation r R w)⁻¹) (w a) (w b) = g a b := by
  rw [GeneralLinear.permutation_conjugate_entry]
  simp

end Membership

section Minimal

variable {r : ℕ}

/-- A minimal representative increases on every source block. -/
theorem IsMinimalRepresentative.lt_of_lt {I J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) {a b : Fin r}
    (hab : kpBlock I a = kpBlock I b) (hlt : a < b) : w a < w b := by
  obtain ⟨x, hx⟩ := Geometric.exists_index_of_blockIndex_eq (kpRootShape r I) (a := a) rfl
  obtain ⟨y, hy⟩ := Geometric.exists_index_of_blockIndex_eq (kpRootShape r I) hab.symm
  rw [← hx, ← hy]
  apply hw.1
  rw [← hx, ← hy] at hlt
  exact (Geometric.index_strictMono _ _).lt_iff_lt.mp hlt

/-- The inverse of a minimal representative increases on every target block. -/
theorem IsMinimalRepresentative.inv_lt_of_lt {I J : Finset (Fin (r - 1))}
    {w : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) {a b : Fin r}
    (hab : kpBlock J a = kpBlock J b) (hlt : a < b) : w⁻¹ a < w⁻¹ b := by
  obtain ⟨x, hx⟩ := Geometric.exists_index_of_blockIndex_eq (kpRootShape r J) (a := a) rfl
  obtain ⟨y, hy⟩ := Geometric.exists_index_of_blockIndex_eq (kpRootShape r J) hab.symm
  rw [← hx, ← hy]
  apply hw.2
  rw [← hx, ← hy] at hlt
  exact (Geometric.index_strictMono _ _).lt_iff_lt.mp hlt

end Minimal

section Chains

variable {r : ℕ}

/-- A function on coordinates that agrees at the two ends of every simple root between
`a ≤ b` takes the same value at `a` and `b`. -/
theorem eq_of_chain {β : Type*} (f : Fin r → β) {a b : Fin r} (hab : a ≤ b)
    (h : ∀ c : Fin (r - 1), a.val ≤ c.val → c.val < b.val → f (rootLow c) = f (rootHigh c)) :
    f a = f b := by
  have hab' : a.val ≤ b.val := hab
  have key : ∀ k : ℕ, ∀ z : Fin r, z.val = a.val + k → z.val ≤ b.val → f a = f z := by
    intro k
    induction k with
    | zero =>
      intro z hz _
      rw [show z = a from Fin.ext (by omega)]
    | succ k ih =>
      intro z hz hzb
      let z' : Fin r := ⟨a.val + k, by omega⟩
      have h1 := ih z' rfl (by change a.val + k ≤ b.val; omega)
      let c : Fin (r - 1) := ⟨a.val + k, by have := b.isLt; omega⟩
      have hc := h c (by change a.val ≤ a.val + k; omega) (by change a.val + k < b.val; omega)
      have hlow : rootLow c = z' := rfl
      have hhigh : rootHigh c = z := Fin.ext (by change a.val + k + 1 = z.val; omega)
      rw [hlow, hhigh] at hc
      exact h1.trans hc
  exact key (b.val - a.val) b (by omega) le_rfl

theorem kpBlock_surjective (I : Finset (Fin (r - 1))) : Function.Surjective (kpBlock I) :=
  fun i => ⟨(kpRootShape r I).index i ⟨0, (kpRootShape r I).positive i⟩,
    Geometric.blockIndex_index _ _ _⟩

end Chains

section Permutations

variable {r : ℕ} {R : Type*} [CommRing R]

/-- A transposition preserves the blocks exactly when it swaps two coordinates of one
block. -/
theorem swap_mem_blockWeyl_iff (I : Finset (Fin (r - 1))) (a b : Fin r) :
    Equiv.swap a b ∈ Geometric.blockWeyl (kpRootShape r I) ↔ kpBlock I a = kpBlock I b := by
  constructor
  · intro h
    have := h a
    rw [Equiv.swap_apply_left] at this
    exact this.symm
  · intro h x
    change kpBlock I (Equiv.swap a b x) = kpBlock I x
    rcases eq_or_ne x a with rfl | hxa
    · rw [Equiv.swap_apply_left]
      exact h.symm
    rcases eq_or_ne x b with rfl | hxb
    · rw [Equiv.swap_apply_right]
      exact h
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- A permutation matrix lies in the standard Levi exactly when the permutation preserves
the blocks. -/
theorem permutation_mem_kpLevi_iff [Nontrivial R] (I : Finset (Fin (r - 1)))
    (w : Equiv.Perm (Fin r)) :
    permutation r R w ∈ (kpRootShape r I).leviSubgroup R ↔
      w ∈ Geometric.blockWeyl (kpRootShape r I) := by
  rw [mem_kpLevi_iff]
  constructor
  · intro h a
    by_contra hne
    have hz := h (w a) a hne
    simp [GeneralLinear.permutation_entry] at hz
  · intro h a b hab
    rw [GeneralLinear.permutation_entry]
    split_ifs with he
    · exfalso
      apply hab
      rw [← he]
      exact h b
    · rfl

theorem permutation_mem_kpLevi_of_mem_blockWeyl (I : Finset (Fin (r - 1)))
    {w : Equiv.Perm (Fin r)} (hw : w ∈ Geometric.blockWeyl (kpRootShape r I)) :
    permutation r R w ∈ (kpRootShape r I).leviSubgroup R := by
  rw [mem_kpLevi_iff]
  intro a b hab
  rw [GeneralLinear.permutation_entry]
  split_ifs with he
  · exfalso
    apply hab
    rw [← he]
    exact hw b
  · rfl

/-- A permutation matrix in a standard parabolic preserves the blocks. -/
theorem mem_blockWeyl_of_permutation_mem_kpParabolic [Nontrivial R]
    (I : Finset (Fin (r - 1))) {w : Equiv.Perm (Fin r)}
    (hw : permutation r R w ∈ (kpRootShape r I).parabolic R) :
    w ∈ Geometric.blockWeyl (kpRootShape r I) := by
  have hle : ∀ v : Equiv.Perm (Fin r), permutation r R v ∈ (kpRootShape r I).parabolic R →
      ∀ a, kpBlock I (v a) ≤ kpBlock I a := by
    intro v hv a
    by_contra hlt
    have hz := (mem_kpParabolic_iff I _).mp hv (v a) a (lt_of_not_ge hlt)
    simp [GeneralLinear.permutation_entry] at hz
  have hinv : permutation r R w⁻¹ ∈ (kpRootShape r I).parabolic R := by
    rw [map_inv]
    exact inv_mem hw
  intro a
  apply le_antisymm (hle w hw a)
  simpa using hle w⁻¹ hinv (w a)

/-- The standard Levi lies in the standard parabolic. -/
theorem kpLevi_le_kpParabolic (I : Finset (Fin (r - 1))) :
    (kpRootShape r I).leviSubgroup R ≤ (kpRootShape r I).parabolic R := by
  intro g hg
  rw [mem_kpParabolic_iff]
  intro a b hab
  exact (mem_kpLevi_iff I g).mp hg a b (ne_of_gt hab)

/-- The standard radical lies in the standard parabolic. -/
theorem kpUnipotent_le_kpParabolic (I : Finset (Fin (r - 1))) :
    (kpRootShape r I).unipotentSubgroup R ≤ (kpRootShape r I).parabolic R := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

/-- The roots of a standard Levi are determined by the Levi subgroup. -/
theorem eq_of_kpLevi_eq [Nontrivial R] {I₁ I₂ : Finset (Fin (r - 1))}
    (h : ∀ g : GeneralLinear r R,
      g ∈ (kpRootShape r I₁).leviSubgroup R ↔ g ∈ (kpRootShape r I₂).leviSubgroup R) :
    I₁ = I₂ := by
  ext c
  rw [← kpBlock_root_eq_iff I₁, ← kpBlock_root_eq_iff I₂, ← swap_mem_blockWeyl_iff,
    ← swap_mem_blockWeyl_iff, ← permutation_mem_kpLevi_iff (R := R),
    ← permutation_mem_kpLevi_iff (R := R)]
  exact h _

/-- The block diagonal part of a matrix in a standard parabolic, in coordinates. -/
theorem leviEmbedding_leviProjection_entry (I : Finset (Fin (r - 1)))
    (p : (kpRootShape r I).parabolic R) (a b : Fin r) :
    (kpRootShape r I).leviEmbedding R ((kpRootShape r I).leviProjection R p) a b =
      if kpBlock I a = kpBlock I b then p.val a b else 0 := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (kpRootShape r I).indexEquiv.surjective a
  obtain ⟨⟨j, y⟩, rfl⟩ := (kpRootShape r I).indexEquiv.surjective b
  change (kpRootShape r I).leviEmbedding R _ ((kpRootShape r I).index i x)
      ((kpRootShape r I).index j y) =
    if kpBlock I ((kpRootShape r I).index i x) = kpBlock I ((kpRootShape r I).index j y)
    then p.val ((kpRootShape r I).index i x) ((kpRootShape r I).index j y) else 0
  rw [kpBlock, kpBlock, Geometric.blockIndex_index, Geometric.blockIndex_index]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, BlockShape.leviEmbedding_apply_same, BlockShape.leviProjection_apply]
  · rw [ite_eq_right hij, BlockShape.leviEmbedding_apply_ne _ _ _ _ _ hij]

/-- Entries of a product `m u` with `m` in the standard Levi and `u` in the standard radical,
inside one block. -/
theorem levi_mul_unipotent_entry (K : Finset (Fin (r - 1))) {m u : GeneralLinear r R}
    (hm : m ∈ (kpRootShape r K).leviSubgroup R) (hu : u ∈ (kpRootShape r K).unipotentSubgroup R)
    {a b : Fin r} (hab : kpBlock K a = kpBlock K b) : (m * u) a b = m a b := by
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [(mem_kpUnipotent_iff K u).mp hu b b le_rfl]
    simp
  · intro c _ hcb
    by_cases hac : kpBlock K a = kpBlock K c
    · rw [(mem_kpUnipotent_iff K u).mp hu c b (le_of_eq (hab.symm.trans hac)), ite_eq_right hcb,
        mul_zero]
    · rw [(mem_kpLevi_iff K m).mp hm a c hac, zero_mul]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- The Levi component of a matrix `m u` of `P_K` whose conjugate `w⁻¹ (m u) w` lies in
`P_I` has the same property. -/
theorem conj_levi_mem_parabolic_of_mul (I K : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r))
    {m u : GeneralLinear r R} (hm : m ∈ (kpRootShape r K).leviSubgroup R)
    (hu : u ∈ (kpRootShape r K).unipotentSubgroup R)
    (h : (permutation r R w)⁻¹ * (m * u) * permutation r R w ∈ (kpRootShape r I).parabolic R) :
    (permutation r R w)⁻¹ * m * permutation r R w ∈ (kpRootShape r I).parabolic R := by
  rw [mem_kpParabolic_iff] at h ⊢
  intro a b hab
  have hz := h a b hab
  rw [permutation_inv_conj_entry] at hz ⊢
  by_cases hK : kpBlock K (w a) = kpBlock K (w b)
  · rw [← levi_mul_unipotent_entry K hm hu hK]
    exact hz
  · exact (mem_kpLevi_iff K m).mp hm _ _ hK

end Permutations

section Survivor

variable {r : ℕ} {I J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}

theorem IsMinimalRepresentative.le_of_le
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) {a b : Fin r}
    (hab : kpBlock I a = kpBlock I b) (hle : a ≤ b) : w a ≤ w b := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (IsMinimalRepresentative.lt_of_lt hw hab hlt).le
  · exact le_rfl

theorem IsMinimalRepresentative.inv_le_of_le
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) {a b : Fin r}
    (hab : kpBlock J a = kpBlock J b) (hle : a ≤ b) : w⁻¹ a ≤ w⁻¹ b := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (IsMinimalRepresentative.inv_lt_of_lt hw hab hlt).le
  · exact le_rfl

/-- Inside one target block, a minimal `w` compares preimages as it compares images. -/
theorem IsMinimalRepresentative.lt_iff_of_kpBlock_eq
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) {a b : Fin r}
    (hab : kpBlock J (w a) = kpBlock J (w b)) : w a < w b ↔ a < b := by
  constructor
  · intro h
    simpa using IsMinimalRepresentative.inv_lt_of_lt hw hab h
  · intro h
    by_contra hn
    rcases (le_of_not_gt hn).lt_or_eq with hlt | heq
    · have := IsMinimalRepresentative.inv_lt_of_lt hw hab.symm hlt
      simp at this
      exact absurd h (not_lt_of_gt this)
    · exact absurd (w.injective heq) (ne_of_gt h)

/-- The permutation `w` carries every `I`-block into a single `J`-block; for permutation
matrices this says `w M_I w⁻¹ ⊆ M_J`. -/
def BlocksInto (I J : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r)) : Prop :=
  ∀ a b : Fin r, kpBlock I a = kpBlock I b → kpBlock J (w a) = kpBlock J (w b)

/-- If conjugation by the permutation matrix of `w` maps `M_I` into `M_J`, then `w` carries
`I`-blocks into `J`-blocks. -/
theorem blocksInto_of_conj_le {R : Type*} [CommRing R] [Nontrivial R]
    (h : ∀ g ∈ (kpRootShape r I).leviSubgroup R,
      permutation r R w * g * (permutation r R w)⁻¹ ∈ (kpRootShape r J).leviSubgroup R) :
    BlocksInto I J w := by
  intro a b hab
  have h1 := h _ (permutation_mem_kpLevi_of_mem_blockWeyl (R := R) I
    ((swap_mem_blockWeyl_iff I a b).mpr hab))
  rw [← map_inv, ← map_mul, ← map_mul, ← Equiv.swap_apply_apply,
    permutation_mem_kpLevi_iff, swap_mem_blockWeyl_iff] at h1
  exact h1

/-- The simple roots of the conjugate `w M_I w⁻¹`: the positions `c` whose two adjacent
coordinates come from one `I`-block under `w⁻¹`. -/
def conjugateRoots (I : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r)) :
    Finset (Fin (r - 1)) :=
  Finset.univ.filter fun c => kpBlock I (w⁻¹ (rootLow c)) = kpBlock I (w⁻¹ (rootHigh c))

theorem mem_conjugateRoots (I : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r))
    (c : Fin (r - 1)) :
    c ∈ conjugateRoots I w ↔ kpBlock I (w⁻¹ (rootLow c)) = kpBlock I (w⁻¹ (rootHigh c)) := by
  simp [conjugateRoots]

/-- For a minimal `w` carrying `I`-blocks into `J`-blocks, the image of an `I`-block is an
interval of coordinates. -/
theorem BlocksInto.between
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hs : BlocksInto I J w) {x z y : Fin r} (hxz : x ≤ z) (hzy : z ≤ y)
    (h : kpBlock I (w⁻¹ x) = kpBlock I (w⁻¹ y)) :
    kpBlock I (w⁻¹ x) = kpBlock I (w⁻¹ z) := by
  have hJ : kpBlock J x = kpBlock J y := by
    simpa using hs _ _ h
  have hxz' : kpBlock J x = kpBlock J z := kpBlock_eq_of_between J hxz hzy hJ
  have hzy' : kpBlock J z = kpBlock J y := hxz'.symm.trans hJ
  exact kpBlock_eq_of_between I (IsMinimalRepresentative.inv_le_of_le hw hxz' hxz)
    (IsMinimalRepresentative.inv_le_of_le hw hzy' hzy) h

/-- The blocks of `w M_I w⁻¹`: two coordinates lie in one block of `conjugateRoots I w`
exactly when their preimages under `w` lie in one `I`-block. -/
theorem kpBlock_conjugateRoots_iff
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hs : BlocksInto I J w) (x y : Fin r) :
    kpBlock (conjugateRoots I w) x = kpBlock (conjugateRoots I w) y ↔
      kpBlock I (w⁻¹ x) = kpBlock I (w⁻¹ y) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [eq_comm, this y x (le_of_not_ge hxy), eq_comm]
  rw [kpBlock_eq_iff_of_le _ hxy]
  constructor
  · intro h
    exact eq_of_chain (fun z => kpBlock I (w⁻¹ z)) hxy
      (fun c h1 h2 => (mem_conjugateRoots I w c).mp (h c h1 h2))
  · intro h c h1 h2
    rw [mem_conjugateRoots]
    have hl := hs.between hw (z := rootLow c) (Fin.le_def.mpr h1)
      (Fin.le_def.mpr (show c.val ≤ y.val by omega)) h
    have hh := hs.between hw (z := rootHigh c)
      (Fin.le_def.mpr (show x.val ≤ c.val + 1 by omega))
      (Fin.le_def.mpr (show c.val + 1 ≤ y.val by omega)) h
    exact hl.symm.trans hh

theorem conjugateRoots_subset (hs : BlocksInto I J w) : conjugateRoots I w ⊆ J := by
  intro c hc
  rw [mem_conjugateRoots] at hc
  rw [← kpBlock_root_eq_iff]
  simpa using hs _ _ hc

/-- `w M_I w⁻¹` is the standard Levi with roots `conjugateRoots I w`. -/
theorem mem_conjugateRoots_levi_iff {R : Type*} [CommRing R]
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hs : BlocksInto I J w) (g : GeneralLinear r R) :
    g ∈ (kpRootShape r (conjugateRoots I w)).leviSubgroup R ↔
      (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).leviSubgroup R := by
  rw [mem_kpLevi_iff, mem_kpLevi_iff]
  simp only [permutation_inv_conj_entry]
  constructor
  · intro h a b hab
    apply h
    rw [Ne, kpBlock_conjugateRoots_iff hw hs]
    simpa using hab
  · intro h x y hxy
    rw [Ne, kpBlock_conjugateRoots_iff hw hs] at hxy
    simpa using h (w⁻¹ x) (w⁻¹ y) hxy

/-- `w M_I w⁻¹` has as many simple roots as `M_I`. -/
theorem card_conjugateRoots
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hs : BlocksInto I J w) : (conjugateRoots I w).card = I.card := by
  have hlen : (kpRootShape r (conjugateRoots I w)).length = (kpRootShape r I).length := by
    let f : Fin r → Fin (kpRootShape r I).length := fun x => kpBlock I (w⁻¹ x)
    have hg := kpBlock_surjective (r := r) (conjugateRoots I w)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨a, ha⟩ := kpBlock_surjective I i
      exact ⟨w a, by simp [f, ha]⟩
    let φ : Fin (kpRootShape r (conjugateRoots I w)).length → Fin (kpRootShape r I).length :=
      fun b => f (Function.surjInv hg b)
    have hφ : Function.Bijective φ := by
      constructor
      · intro b b' hbb
        have := (kpBlock_conjugateRoots_iff hw hs _ _).mpr hbb
        rwa [Function.surjInv_eq hg, Function.surjInv_eq hg] at this
      · intro i
        obtain ⟨x, hx⟩ := hf i
        refine ⟨kpBlock (conjugateRoots I w) x, ?_⟩
        have h1 : kpBlock (conjugateRoots I w) (Function.surjInv hg
            (kpBlock (conjugateRoots I w) x)) = kpBlock (conjugateRoots I w) x :=
          Function.surjInv_eq hg _
        rw [← hx]
        exact (kpBlock_conjugateRoots_iff hw hs _ _).mp h1
    simpa using Fintype.card_congr (Equiv.ofBijective φ hφ)
  have h1 := BlockShape.leviRootSubsetEquiv_card (kpRootShape r (conjugateRoots I w))
  have h2 := BlockShape.leviRootSubsetEquiv_card (kpRootShape r I)
  rw [leviRootSubsetEquiv_kpRootShape] at h1 h2
  rw [h1, h2, hlen]

variable {R : Type*} [CommRing R]

/-- Survivor intersections: an element of `M_J` whose conjugate `w⁻¹ g w` lies in `P_I` lies
in the standard parabolic with roots `conjugateRoots I w`, and conversely. -/
theorem conj_mem_parabolic_iff_of_levi
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hs : BlocksInto I J w) {g : GeneralLinear r R} (hg : g ∈ (kpRootShape r J).leviSubgroup R) :
    (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).parabolic R ↔
      g ∈ (kpRootShape r (conjugateRoots I w)).parabolic R := by
  rw [mem_kpParabolic_iff, mem_kpParabolic_iff]
  simp only [permutation_inv_conj_entry]
  constructor
  · intro h x y hxy
    by_cases hJ : kpBlock J x = kpBlock J y
    · have hyx : y < x := lt_of_kpBlock_lt _ hxy
      have hne : kpBlock I (w⁻¹ y) ≠ kpBlock I (w⁻¹ x) := by
        rw [Ne, ← kpBlock_conjugateRoots_iff hw hs]
        exact ne_of_lt hxy
      have hlt : w⁻¹ y < w⁻¹ x := IsMinimalRepresentative.inv_lt_of_lt hw hJ.symm hyx
      simpa using h (w⁻¹ x) (w⁻¹ y) (kpBlock_lt_of_lt_of_ne I hlt hne)
    · exact (mem_kpLevi_iff J g).mp hg x y hJ
  · intro h a b hab
    by_cases hJ : kpBlock J (w a) = kpBlock J (w b)
    · have hba : b < a := lt_of_kpBlock_lt _ hab
      have hwba : w b < w a :=
        (IsMinimalRepresentative.lt_iff_of_kpBlock_eq hw hJ.symm).mpr hba
      have hne : kpBlock (conjugateRoots I w) (w b) ≠ kpBlock (conjugateRoots I w) (w a) := by
        rw [Ne, kpBlock_conjugateRoots_iff hw hs]
        simpa using ne_of_lt hab
      exact h (w a) (w b) (kpBlock_lt_of_lt_of_ne _ hwba hne)
    · exact (mem_kpLevi_iff J g).mp hg _ _ hJ

/-- Survivor radicals: an element of the radical with roots `conjugateRoots I w` inside `M_J`
is conjugated by `w⁻¹` into `U_I`. -/
theorem conj_mem_unipotent_of_conjugateRoots
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hs : BlocksInto I J w) {g : GeneralLinear r R}
    (hg : g ∈ (kpRootShape r (conjugateRoots I w)).unipotentSubgroup R)
    (hgJ : g ∈ (kpRootShape r J).leviSubgroup R) :
    (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).unipotentSubgroup R := by
  rw [mem_kpUnipotent_iff] at hg ⊢
  intro a b hab
  rw [permutation_inv_conj_entry]
  by_cases hJ : kpBlock J (w a) = kpBlock J (w b)
  · have hle : kpBlock (conjugateRoots I w) (w b) ≤ kpBlock (conjugateRoots I w) (w a) := by
      rcases hab.lt_or_eq with hlt | heq
      · have hba : b < a := lt_of_kpBlock_lt _ hlt
        exact kpBlock_monotone _
          ((IsMinimalRepresentative.lt_iff_of_kpBlock_eq hw hJ.symm).mpr hba).le
      · apply le_of_eq
        rw [kpBlock_conjugateRoots_iff hw hs]
        simpa using heq
    rw [hg _ _ hle]
    simp
  · have hab' : a ≠ b := by
      rintro rfl
      exact hJ rfl
    rw [(mem_kpLevi_iff J g).mp hgJ _ _ hJ, ite_eq_right hab']

/-- Survivor radicals: an element of `U_J` whose conjugate by `w⁻¹` lies in `P_I` is
conjugated into `U_I`. -/
theorem conj_mem_unipotent_of_unipotent (hs : BlocksInto I J w) {g : GeneralLinear r R}
    (hg : g ∈ (kpRootShape r J).unipotentSubgroup R)
    (hgI : (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).parabolic R) :
    (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).unipotentSubgroup R := by
  rw [mem_kpUnipotent_iff] at hg ⊢
  rw [mem_kpParabolic_iff] at hgI
  intro a b hab
  by_cases hJ : kpBlock J (w b) ≤ kpBlock J (w a)
  · rw [permutation_inv_conj_entry, hg _ _ hJ]
    simp
  · rcases hab.lt_or_eq with hlt | heq
    · have hab' : a ≠ b := fun h => (ne_of_lt hlt) (by rw [h])
      rw [hgI a b hlt, ite_eq_right hab']
    · exact absurd (le_of_eq (hs _ _ heq)) hJ

/-- The roots of `I` whose two coordinates land in one `J`-block under `w`. -/
def vanishingRoots (I J : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r)) :
    Finset (Fin (r - 1)) :=
  I.filter fun c => kpBlock J (w (rootLow c)) = kpBlock J (w (rootHigh c))

theorem vanishingRoots_subset : vanishingRoots I J w ⊆ I := Finset.filter_subset _ _

/-- If `w` does not carry `I`-blocks into `J`-blocks, the vanishing roots form a proper
subset of `I`. -/
theorem vanishingRoots_ssubset (hs : ¬ BlocksInto I J w) : vanishingRoots I J w ⊂ I := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨vanishingRoots_subset, fun heq => hs ?_⟩
  intro a b hab
  wlog hle : a ≤ b generalizing a b
  · exact (this b a hab.symm (le_of_not_ge hle)).symm
  have hch := (kpBlock_eq_iff_of_le I hle).mp hab
  apply eq_of_chain (fun z => kpBlock J (w z)) hle
  intro c h1 h2
  have hc : c ∈ vanishingRoots I J w := by
    rw [heq]
    exact hch c h1 h2
  exact (Finset.mem_filter.mp hc).2

/-- Vanishing radicals: the radical with roots `vanishingRoots I J w` inside `M_I` is
conjugated by `w` into `U_J`. -/
theorem conj_mem_unipotent_of_vanishingRoots
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    {u : GeneralLinear r R}
    (hu : u ∈ (kpRootShape r (vanishingRoots I J w)).unipotentSubgroup R)
    (huI : u ∈ (kpRootShape r I).leviSubgroup R) :
    permutation r R w * u * (permutation r R w)⁻¹ ∈ (kpRootShape r J).unipotentSubgroup R := by
  rw [mem_kpUnipotent_iff] at hu ⊢
  intro x y hxy
  obtain ⟨a, rfl⟩ := w.surjective x
  obtain ⟨b, rfl⟩ := w.surjective y
  rw [permutation_conj_entry]
  by_cases hI : kpBlock I a = kpBlock I b
  · by_cases hle : kpBlock (vanishingRoots I J w) b ≤ kpBlock (vanishingRoots I J w) a
    · rw [hu a b hle]
      simp
    · exfalso
      have hlt := lt_of_not_ge hle
      have hab : a < b := lt_of_kpBlock_lt _ hlt
      have hwab : w a < w b := IsMinimalRepresentative.lt_of_lt hw hI hab
      have hJ : kpBlock J (w a) = kpBlock J (w b) :=
        le_antisymm (kpBlock_monotone J hwab.le) hxy
      apply ne_of_lt hlt
      apply eq_of_chain (kpBlock (vanishingRoots I J w)) hab.le
      intro c h1 h2
      rw [kpBlock_root_eq_iff]
      refine Finset.mem_filter.mpr ⟨(kpBlock_eq_iff_of_le I hab.le).mp hI c h1 h2, ?_⟩
      have hal : a ≤ rootLow c := Fin.le_def.mpr h1
      have hah : a ≤ rootHigh c := Fin.le_def.mpr (show a.val ≤ c.val + 1 by omega)
      have hlb : rootLow c ≤ b := Fin.le_def.mpr (show c.val ≤ b.val by omega)
      have hhb : rootHigh c ≤ b := Fin.le_def.mpr (show c.val + 1 ≤ b.val by omega)
      have hIl : kpBlock I a = kpBlock I (rootLow c) := kpBlock_eq_of_between I hal hlb hI
      have hIh : kpBlock I a = kpBlock I (rootHigh c) := kpBlock_eq_of_between I hah hhb hI
      have hIlb : kpBlock I (rootLow c) = kpBlock I b := hIl.symm.trans hI
      have hIhb : kpBlock I (rootHigh c) = kpBlock I b := hIh.symm.trans hI
      have e1 := kpBlock_eq_of_between J (IsMinimalRepresentative.le_of_le hw hIl hal)
        (IsMinimalRepresentative.le_of_le hw hIlb hlb) hJ
      have e2 := kpBlock_eq_of_between J (IsMinimalRepresentative.le_of_le hw hIh hah)
        (IsMinimalRepresentative.le_of_le hw hIhb hhb) hJ
      exact e1.symm.trans e2
  · have hab : a ≠ b := by
      rintro rfl
      exact hI rfl
    rw [(mem_kpLevi_iff I u).mp huI a b hI, ite_eq_right (w.injective.ne hab)]

end Survivor

section DoubleCosets

variable {r : ℕ} {I J K : Finset (Fin (r - 1))}

/-- Uniqueness of Bruhat representatives: if the inverse permutation matrices of `v` and of a
minimal `w` lie in one double coset `P_I \ GL_r / P_J`, then `v ∈ W_J w W_I`. -/
theorem exists_weyl_of_parabolic_doubleCoset {F : Type*} [Field F] {v w : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    {p q : GeneralLinear r F} (hp : p ∈ (kpRootShape r I).parabolic F)
    (hq : q ∈ (kpRootShape r J).parabolic F)
    (hv : (permutation r F v)⁻¹ = p * (permutation r F w)⁻¹ * q) :
    ∃ a ∈ Geometric.blockWeyl (kpRootShape r J), ∃ b ∈ Geometric.blockWeyl (kpRootShape r I),
      v = a * w * b := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
  obtain ⟨v', hv'⟩ := (Geometric.weylMinimalRepresentativeTheorem r hr (kpRootShape r I)
    (kpRootShape r J)).2 (DoubleCoset.mk _ _ v)
  have h1 := Geometric.inverse_permutation_doubleCoset_eq_of_weyl_eq F (kpRootShape r I)
    (kpRootShape r J) hv'
  have h2 : DoubleCoset.mk ((kpRootShape r I).parabolic F) ((kpRootShape r J).parabolic F)
      (permutation r F w)⁻¹ =
      DoubleCoset.mk ((kpRootShape r I).parabolic F) ((kpRootShape r J).parabolic F)
        (permutation r F v)⁻¹ :=
    DoubleCoset.eq.mpr ⟨p, hp, q, hq, hv⟩
  have h3 : v' = ⟨w, hw⟩ :=
    (AllField.Geometric.padicParabolicBruhat F r hr (kpRootShape r I) (kpRootShape r J)).1
      (h1.trans h2.symm)
  have h4 : DoubleCoset.mk (Geometric.blockWeyl (kpRootShape r J))
      (Geometric.blockWeyl (kpRootShape r I)) w = DoubleCoset.mk _ _ v := by
    rw [← hv', h3]
    rfl
  exact DoubleCoset.eq.mp h4

/-- If `v ∈ W_J w W_I` conjugates `M_I` onto `M_J`, so does `w`, and `w⁻¹ v` lies in `M_I`. -/
theorem conj_levi_of_weyl {R : Type*} [CommRing R] {v w a b : Equiv.Perm (Fin r)}
    (ha : a ∈ Geometric.blockWeyl (kpRootShape r J))
    (hb : b ∈ Geometric.blockWeyl (kpRootShape r I)) (hv : v = a * w * b)
    (hvM : ∀ g : GeneralLinear r R, g ∈ (kpRootShape r J).leviSubgroup R ↔
      (permutation r R v)⁻¹ * g * permutation r R v ∈ (kpRootShape r I).leviSubgroup R) :
    (∀ g : GeneralLinear r R, g ∈ (kpRootShape r J).leviSubgroup R ↔
      (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).leviSubgroup R) ∧
      (permutation r R w)⁻¹ * permutation r R v ∈ (kpRootShape r I).leviSubgroup R := by
  have hA := permutation_mem_kpLevi_of_mem_blockWeyl (R := R) J ha
  have hB := permutation_mem_kpLevi_of_mem_blockWeyl (R := R) I hb
  have hw : permutation r R w =
      (permutation r R a)⁻¹ * permutation r R v * (permutation r R b)⁻¹ := by
    rw [hv, map_mul, map_mul]
    group
  constructor
  · intro g
    have e : (permutation r R w)⁻¹ * g * permutation r R w =
        permutation r R b * ((permutation r R v)⁻¹ *
          (permutation r R a * g * (permutation r R a)⁻¹) * permutation r R v) *
          (permutation r R b)⁻¹ := by
      rw [hw]
      group
    rw [e, Subgroup.mul_mem_cancel_right _ (inv_mem hB), Subgroup.mul_mem_cancel_left _ hB,
      ← hvM, Subgroup.mul_mem_cancel_right _ (inv_mem hA), Subgroup.mul_mem_cancel_left _ hA]
  · have e : (permutation r R w)⁻¹ * permutation r R v =
        permutation r R b *
          ((permutation r R v)⁻¹ * permutation r R a * permutation r R v) := by
      rw [hw]
      group
    rw [e]
    exact mul_mem hB ((hvM _).mp hA)

/-- Bruhat decomposition inside a standard Levi: every element of `M_K` lies in
`(P_I ∩ M_K) w⁻¹ (P_J ∩ M_K)` for a minimal `w` whose permutation matrix lies in `M_K`. -/
theorem exists_minimal_doubleCoset_in_levi {F : Type*} [Field F] (hIK : I ⊆ K) (hJK : J ⊆ K)
    {x : GeneralLinear r F} (hx : x ∈ (kpRootShape r K).leviSubgroup F) :
    ∃ w : Equiv.Perm (Fin r), IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w ∧
      permutation r F w ∈ (kpRootShape r K).leviSubgroup F ∧
      ∃ p ∈ (kpRootShape r I).parabolic F ⊓ (kpRootShape r K).leviSubgroup F,
      ∃ q ∈ (kpRootShape r J).parabolic F ⊓ (kpRootShape r K).leviSubgroup F,
        x = p * (permutation r F w)⁻¹ * q := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    refine ⟨1, ⟨fun i => (Fin.elim0 (i.cast ?_)), fun i => (Fin.elim0 (i.cast ?_))⟩,
      by rw [map_one]; exact one_mem _, 1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩ <;>
      exact Nat.le_zero.mp (BlockShape.length_le _)
  obtain ⟨⟨w, hw⟩, hwx⟩ := (AllField.Geometric.padicParabolicBruhat F r hr (kpRootShape r I)
    (kpRootShape r J)).2 (DoubleCoset.mk _ _ x)
  obtain ⟨p, hp, q, hq, hxpq⟩ := DoubleCoset.eq.mp hwx
  have hPK : ∀ {y}, y ∈ (kpRootShape r K).leviSubgroup F → y ∈ (kpRootShape r K).parabolic F :=
    fun hy => kpLevi_le_kpParabolic K hy
  have hpK := parabolic_kpRootShape_mono (R := F) hIK hp
  have hqK := parabolic_kpRootShape_mono (R := F) hJK hq
  have hwinv : (permutation r F w)⁻¹ ∈ (kpRootShape r K).parabolic F := by
    have e : (permutation r F w)⁻¹ = p⁻¹ * x * q⁻¹ := by
      rw [hxpq]
      group
    rw [e]
    exact mul_mem (mul_mem (inv_mem hpK) (hPK hx)) (inv_mem hqK)
  have hwK : w ∈ Geometric.blockWeyl (kpRootShape r K) := by
    have := mem_blockWeyl_of_permutation_mem_kpParabolic (R := F) K
      (show permutation r F w⁻¹ ∈ _ by rw [map_inv]; exact hwinv)
    simpa using inv_mem this
  have hwM := permutation_mem_kpLevi_of_mem_blockWeyl (R := F) K hwK
  let blk : (kpRootShape r K).parabolic F →* GeneralLinear r F :=
    ((kpRootShape r K).leviEmbedding F).comp ((kpRootShape r K).leviProjection F)
  have hblk : ∀ (y : (kpRootShape r K).parabolic F) (a b : Fin r),
      blk y a b = if kpBlock K a = kpBlock K b then y.val a b else 0 :=
    fun y a b => leviEmbedding_leviProjection_entry K y a b
  have hfix : ∀ (y : (kpRootShape r K).parabolic F),
      y.val ∈ (kpRootShape r K).leviSubgroup F → blk y = y.val := by
    intro y hy
    ext a b
    rw [hblk]
    split_ifs with h
    · rfl
    · exact ((mem_kpLevi_iff K _).mp hy a b h).symm
  have hlevi : ∀ y, blk y ∈ (kpRootShape r K).leviSubgroup F := fun y => ⟨_, rfl⟩
  have hpar : ∀ (L : Finset (Fin (r - 1))) (y : (kpRootShape r K).parabolic F),
      y.val ∈ (kpRootShape r L).parabolic F → blk y ∈ (kpRootShape r L).parabolic F := by
    intro L y hy
    rw [mem_kpParabolic_iff] at hy ⊢
    intro a b hab
    rw [hblk]
    split_ifs
    · exact hy a b hab
    · rfl
  let p' : (kpRootShape r K).parabolic F := ⟨p, hpK⟩
  let q' : (kpRootShape r K).parabolic F := ⟨q, hqK⟩
  let w' : (kpRootShape r K).parabolic F := ⟨(permutation r F w)⁻¹, hwinv⟩
  let x' : (kpRootShape r K).parabolic F := ⟨x, hPK hx⟩
  have hx' : x' = p' * w' * q' := Subtype.ext hxpq
  refine ⟨w, hw, hwM, blk p', ⟨hpar I p' hp, hlevi p'⟩, blk q', ⟨hpar J q' hq, hlevi q'⟩, ?_⟩
  have e := congrArg blk hx'
  rw [map_mul, map_mul, hfix x' hx, hfix w' (inv_mem hwM)] at e
  exact e

end DoubleCosets

end Langlands.KazhdanPatterson
