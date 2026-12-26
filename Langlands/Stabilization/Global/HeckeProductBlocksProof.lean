import Langlands.Stabilization.Global.HeckeProductBlocks
import Langlands.Stabilization.Global.HeckeProductRowsProof

/-! # Leading blocks from product orbit equations: proof

`heckeProductBlocks` proves `HeckeProductBlocksStatement`. For an active
index `l` of a regular localization, the finite closures towards leading
orbits at the places of `S` give a finite set of orbit tuples through the
leading tuple of `l`. The block consists of `l` and of the active indices
with a nonzero weighted contribution on one of these tuples. One assembled
family realizing the weighted row of the leading tuple of an index, and the
unweighted entries on the whole block, is the probe of that index. The rank
at a place is the exponent norm followed by the Levi dimension in reverse
order. The global vanishing then follows from `HeckePositiveStatement`.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj ComplexOrder
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

namespace LocalFamily.Expansion.Rows

variable {A : LocalFamily.{j,p}} {P : LocalFamily.Expansion.{j,p,w,t} A}
  (R : LocalFamily.Expansion.Rows.{j,p,y,w,t} P)

/-- The order at one place: the exponent norm, then the Levi dimension in
reverse order. -/
private def rank (o : R.Orbit) : ℝ ×ₗ ℕᵒᵈ := toLex (R.norm o, OrderDual.toDual (R.dim o))

variable {R}

/-- A nonzero entry comes from a nonzero occurrence on the given orbit. -/
private theorem exists_of_entry_ne_zero {o : R.Orbit} {d : P.I} (h : R.entry o d ≠ 0) :
    ∃ s ∈ R.terms d, R.orbit s = o ∧ R.n d s ≠ 0 := by
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases ho : R.orbit s = o
  · rw [ite_eq_left ho] at hne
    exact ⟨s, hs, ho, left_ne_zero_of_mul hne⟩
  · rw [ite_eq_right ho] at hne
    exact absurd rfl hne

/-- At an orbit with the norm and dimension of the leading orbit of `d`, every
summand of the entry is nonnegative. -/
private theorem entry_summand_nonneg (hT : R.Triangular) {o : R.Orbit} {d : P.I}
    (hn : R.norm o = R.norm (R.leading d)) (hd : R.dim o = R.dim (R.leading d))
    {s : R.J} (hs : s ∈ R.terms d) :
    (0 : ℂ) ≤ if R.orbit s = o then R.n d s * (R.γ s : ℂ) else 0 := by
  by_cases ho : R.orbit s = o
  · rw [ite_eq_left ho]
    by_cases h0 : R.n d s = 0
    · rw [h0, zero_mul]
    · have h := hT d s hs h0
      rw [ho] at h
      exact mul_nonneg ((h.2 hn).2 hd.symm).le (Complex.zero_le_real.mpr (R.positive s).le)
  · rw [ite_eq_right ho]

private theorem entry_nonneg (hT : R.Triangular) {o : R.Orbit} {d : P.I}
    (hn : R.norm o = R.norm (R.leading d)) (hd : R.dim o = R.dim (R.leading d)) :
    0 ≤ R.entry o d :=
  Finset.sum_nonneg fun _ hs => entry_summand_nonneg hT hn hd hs

/-- A nonzero entry at `o` can only increase the rank towards the leading
orbit of `d`, and at equal rank it is positive. -/
private theorem rank_le_of_entry_ne_zero (hT : R.Triangular) {o : R.Orbit} {d : P.I}
    (h : R.entry o d ≠ 0) :
    R.rank o ≤ R.rank (R.leading d) ∧ (R.rank o = R.rank (R.leading d) → 0 < R.entry o d) := by
  obtain ⟨s, hs, ho, hn⟩ := exists_of_entry_ne_zero h
  have ht := hT d s hs hn
  rw [ho] at ht
  refine ⟨Prod.Lex.toLex_le_toLex'.mpr
    ⟨ht.1, fun he => OrderDual.toDual_le_toDual.mpr (ht.2 he).1⟩, fun he => ?_⟩
  simp only [rank, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at he
  exact lt_of_le_of_ne (entry_nonneg hT he.1 he.2) (Ne.symm h)

end LocalFamily.Expansion.Rows

/-- A finite set `s` is enumerated by the natural numbers below some `N`. -/
private theorem exists_code {α : Type*} (s : Finset α) (d : α) :
    ∃ (N : ℕ) (dec : ℕ → α), (∀ b < N, dec b ∈ s) ∧
      (∀ b < N, ∀ b' < N, dec b = dec b' → b = b') ∧ ∀ x ∈ s, ∃ b < N, dec b = x := by
  refine ⟨s.card, fun b => if h : b < s.card then (s.equivFin.symm ⟨b, h⟩).val else d,
    fun b hb => ?_, fun b hb b' hb' h => ?_, fun x hx => ?_⟩
  · simp only [dite_eq_left hb]
    exact (s.equivFin.symm ⟨b, hb⟩).property
  · simp only [dite_eq_left hb, dite_eq_left hb'] at h
    have := s.equivFin.symm.injective (Subtype.ext h)
    exact congrArg Fin.val this
  · refine ⟨(s.equivFin ⟨x, hx⟩).val, (s.equivFin ⟨x, hx⟩).isLt, ?_⟩
    simp only [dite_eq_left (s.equivFin ⟨x, hx⟩).isLt, Fin.eta, Equiv.symm_apply_apply]

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : FamilySystem.PositiveExpansion.{u,i,r,k,z} A}
  (K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E)

private theorem active_of_contribution_ne_zero {o : K.Orbit} {l : E.I}
    (h : K.contribution o l ≠ 0) : l ∈ K.active := by
  by_contra hl
  exact h (by rw [contribution, dite_eq_right hl])

private theorem contribution_of_active (o : K.Orbit) (x : K.active) :
    K.contribution o x.val = E.c x.val * K.entry o (K.label x) := by
  rw [contribution, dite_eq_left x.property]

/-- If the sets `Bv v` are closed towards leading orbits, an active index with
a nonzero contribution on a tuple in their product has its leading tuple in
the product. -/
private theorem leading_mem {Bv : ∀ v, Finset (K.R v).Orbit}
    (hcl : ∀ v, ∀ d, ∀ s ∈ (K.R v).terms d, (K.R v).n d s ≠ 0 →
      (K.R v).orbit s ∈ Bv v → (K.R v).leading d ∈ Bv v)
    {o : K.Orbit} (ho : o ∈ Fintype.piFinset Bv) (x : K.active)
    (h : K.contribution o x.val ≠ 0) : K.leading (K.label x) ∈ Fintype.piFinset Bv := by
  rw [contribution_of_active] at h
  have he : K.entry o (K.label x) ≠ 0 := right_ne_zero_of_mul h
  rw [Fintype.mem_piFinset] at ho ⊢
  intro v
  have hv : (K.R v).entry (o v) (K.label x v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp he v (Finset.mem_univ v)
  obtain ⟨s, hs, hso, hn⟩ := LocalFamily.Expansion.Rows.exists_of_entry_ne_zero hv
  exact hcl v _ s hs hn (hso ▸ ho v)

/-- The leading block of an active index of a regular localization, given the
product rows. -/
private theorem hasBlock_of_productRows (hreg : K.Regular) (hrows : K.ProductRows)
    (l : E.I) (hl : l ∈ K.active) : K.HasBlock l := by
  let l₀ : K.active := ⟨l, hl⟩
  choose Bv hBv hcl using fun v => hreg.finite v ((K.R v).leading (K.label l₀ v))
  have hfin : {x : K.active | ∃ o ∈ Fintype.piFinset Bv, K.contribution o x.val ≠ 0}.Finite := by
    have hU : (⋃ o ∈ (Fintype.piFinset Bv : Set K.Orbit),
        Function.support (K.contribution o)).Finite :=
      (Fintype.piFinset Bv).finite_toSet.biUnion fun o _ => hrows.support o
    refine (Set.Finite.preimage Subtype.val_injective.injOn hU).subset ?_
    rintro x ⟨o, ho, hx⟩
    exact Set.mem_iUnion₂.mpr ⟨o, Finset.mem_coe.mpr ho, hx⟩
  let T : Finset K.active := insert l₀ hfin.toFinset
  have hl₀ : l₀ ∈ T := Finset.mem_insert_self _ _
  have hlead : ∀ x ∈ T, K.leading (K.label x) ∈ Fintype.piFinset Bv := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Fintype.mem_piFinset.mpr fun v => hBv v
    · obtain ⟨o, ho, hne⟩ := hfin.mem_toFinset.mp hx
      exact K.leading_mem hcl ho x hne
  have hclosed : ∀ x ∈ T, ∀ l', K.contribution (K.leading (K.label x)) l' ≠ 0 →
      ∃ y ∈ T, y.val = l' := by
    intro x hx l' hne
    have hl' := K.active_of_contribution_ne_zero hne
    exact ⟨⟨l', hl'⟩, Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨_, hlead x hx, hne⟩), rfl⟩
  clear_value T
  choose Y hY using fun x : K.active => hrows.realize (K.leading (K.label x)) T
  obtain ⟨N, dec, hdecT, hdecinj, hdecsurj⟩ := exists_code (T ×ˢ T) (l₀, l₀)
  obtain ⟨act, hact⟩ : ∃ act : E.I → K.active, ∀ x : K.active, act x.val = x :=
    ⟨fun i => if h : i ∈ K.active then ⟨i, h⟩ else l₀, fun x => by simp [x.property]⟩
  unfold HasBlock
  refine ⟨{ indices := T.image Subtype.val
            S := K.S
            Rank := ℝ ×ₗ ℕᵒᵈ
            weight := fun i q => (K.R q).rank ((K.R q).leading (K.label (act i) q))
            probe := fun i => ⟨1, fun _ => Y (act i), fun _ => 1⟩
            outside := ?outside
            terms := fun i => (Finset.range N).filter fun b => ((dec b).1 : E.I) = i
            source := fun b => (dec b).2.val
            n := fun b q => (K.R q).entry ((K.R q).leading (K.label (dec b).1 q))
              (K.label (dec b).2 q)
            mult := fun _ => 1
            entries := ?entries
            positive := ?positive
            diagonal := ?diagonal
            triangular := ?triangular }, ?mem, rfl, ?probes⟩
  case outside =>
    intro i hi l' hl'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    simp only [PositiveCharacters.Probe.eval, Fin.sum_univ_one, one_mul, hact]
    change E.term l' (Y x) = 0
    rw [(hY x).2.1 l']
    by_contra hne
    obtain ⟨y, hy, rfl⟩ := hclosed x hx l' hne
    exact hl' (Finset.mem_image_of_mem _ hy)
  case entries =>
    intro i hi l' hl'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨b₀, hb₀, hd₀⟩ := hdecsurj (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
    have hb₀T : b₀ ∈ (Finset.range N).filter fun b => ((dec b).1 : E.I) = x.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb₀, by rw [hd₀]⟩
    simp only [PositiveCharacters.Probe.eval, Fin.sum_univ_one, one_mul, hact]
    rw [(hY x).2.2 y hy, Finset.sum_eq_single_of_mem b₀ hb₀T]
    · simp only [hd₀, ite_true, Complex.ofReal_one, mul_one]
      rfl
    · intro b hb hne
      rw [ite_eq_right]
      intro hsrc
      obtain ⟨hbN, hb1⟩ := Finset.mem_filter.mp hb
      apply hne
      apply hdecinj b (Finset.mem_range.mp hbN) b₀ hb₀
      rw [hd₀]
      exact Prod.ext (Subtype.ext hb1) (Subtype.ext hsrc)
  case positive =>
    intro i hi b hb
    obtain ⟨hbN, -⟩ := Finset.mem_filter.mp hb
    exact ⟨Finset.mem_image_of_mem _
      (Finset.mem_product.mp (hdecT b (Finset.mem_range.mp hbN))).2, one_pos⟩
  case diagonal =>
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b₀, hb₀, hd₀⟩ := hdecsurj (x, x) (Finset.mem_product.mpr ⟨hx, hx⟩)
    refine ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb₀, by rw [hd₀]⟩,
      by rw [hd₀], fun q => ?_⟩
    show (K.R q).entry ((K.R q).leading (K.label (dec b₀).1 q)) (K.label (dec b₀).2 q) ≠ 0
    rw [hd₀]
    exact (LocalFamily.Expansion.Rows.entry_leading_pos (K.R q) (hreg.triangular q) _).ne'
  case triangular =>
    intro i hi b hb q hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨-, hb1⟩ := Finset.mem_filter.mp hb
    have h1 : (dec b).1 = x := Subtype.ext hb1
    simp only [hact]
    change (K.R q).entry ((K.R q).leading (K.label (dec b).1 q)) (K.label (dec b).2 q) ≠ 0 at hn
    rw [h1] at hn ⊢
    exact LocalFamily.Expansion.Rows.rank_le_of_entry_ne_zero (hreg.triangular q) hn
  case mem =>
    exact Finset.mem_image_of_mem _ hl₀
  case probes =>
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨x.property, rfl, fun _ => ⟨rfl, (hY (act x.val)).1⟩⟩

end FamilySystem.PositiveExpansion.Localization

/-- Arthur's Proposition 3.5.1 in the form of `HeckeProductBlocksStatement`:
leading blocks in every regular localization, and global vanishing of the
coefficients when every index localizes. -/
theorem heckeProductBlocks : HeckeProductBlocksStatement.{u,i,r,k,z,j,p,w,t,y} := by
  intro hP F _ _ G _ W _ _ D L a A E hB
  have hpos := (hP.positive hP.leading).2 A E hB
  have hfin : ∀ Y, (Function.support fun l => E.term l Y).Finite := fun Y => (hpos.1 Y).1
  have hblock : ∀ K : FamilySystem.PositiveExpansion.Localization.{u,i,r,j,p,w,t,y,k,z} E,
      K.Regular → ∀ l ∈ K.active, K.HasBlock l := by
    intro K hK l hl
    have hrows := (hP.rows hP.place hP.family hP.single K hB hfin hK.inputs).1
    exact K.hasBlock_of_productRows hK hrows l hl
  refine ⟨hblock, fun hloc => ?_⟩
  have hiso : E.Isolates := by
    intro l
    obtain ⟨K, hK, hl⟩ := hloc l
    obtain ⟨B, hlB, -⟩ := hblock K hK l hl
    exact ⟨B, hlB⟩
  exact ⟨hiso, hpos.2 hiso⟩

end Langlands.Stabilization.Global
