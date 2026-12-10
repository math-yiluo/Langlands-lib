import Langlands.Analysis.SeveralComplex.CartanCube.GlueSyz
import Langlands.Analysis.SeveralComplex.CartanCube.IntervalInduction
import Langlands.Analysis.SeveralComplex.CartanCube.Coherence

/-! # The induction step of Cartan's theorems along a family of slabs

A *slab family* over `[a, b]` is a family of sets `K u v` (`a ≤ u ≤ v ≤ b`) in a complex normed
space which behaves like the slabs `{u ≤ φ ≤ v}` of a cube for a real coordinate `φ`: adjacent
slabs `K u v`, `K v w` have union `K u w` and intersection the slice `K v v`, they have the
additive Cousin property and the splitting property, and the slabs `K u v` with `u, v` close to
`t` lie in any given open neighbourhood of the slice `K t t`.

`SlabFamily.engine` is the induction step of the proof of Cartan's Theorems A and B on cubes: if
every coherent sheaf satisfies Theorems A' and B (in the form `HasGens`, `HasSyz`) near every
slice `K t t`, then a coherent sheaf satisfies them near `K a b`. Theorem A' is glued from left
to right by the multiplicative gluing `hasGens_union` (`SlabFamily.hasGens`), and Theorem B by
the additive gluing `inSpan_union`, using Theorem A' for the relation sheaves of the generators
(`SlabFamily.inSpan`). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace

section Restrict

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X} {F : CSheaf 𝒪}

/-- To prove `HasSyz F K` it suffices to consider neighbourhoods inside a fixed open set
containing `K`. -/
lemma HasSyz.of_le {K : Set X} {Y : Opens X} (hKY : K ⊆ Y)
    (h : ∀ (U : Opens X), K ⊆ U → U ≤ Y → ∀ (m : ℕ) (ν : Fin m → F.M U), Generates F ν →
      ∀ s : F.M U, InSpan F ν s K) : HasSyz F K := by
  intro U hKU m ν hν s
  have hUY : U ⊓ Y ≤ U := inf_le_left
  obtain ⟨W, hW, hKW, a, ha⟩ := h (U ⊓ Y) (fun x hx => ⟨hKU hx, hKY hx⟩) inf_le_right m
    (F.resT hUY ν) (hν.resT hUY) (F.res hUY s)
  refine ⟨W, hW.trans hUY, hKW, a, ?_⟩
  rw [F.res_res] at ha
  simpa [CSheaf.resT, F.res_res] using ha

end Restrict

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A family of sets `K u v`, `a ≤ u ≤ v ≤ b`, behaving like the slabs of a cube in one real
direction. -/
structure SlabFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : ℝ) where
  /-- The slab between the levels `u` and `v`. -/
  K : ℝ → ℝ → Set E
  union : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b → K u v ∪ K v w = K u w
  inter : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b → K u v ∩ K v w = K v v
  cousin : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b → CousinPair (K u v) (K v w)
  split : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b → SplitPair (K u v) (K v w)
  tube : ∀ t, a ≤ t → t ≤ b → ∀ U : Set E, IsOpen U → K t t ⊆ U →
    ∃ δ > 0, ∀ u v, a ≤ u → u ≤ v → v ≤ b → t - δ < u → v < t + δ → K u v ⊆ U

namespace SlabFamily

variable {a b : ℝ} (S : SlabFamily E a b)

/-- Every slab lies in the whole family. -/
lemma subset {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) : S.K u v ⊆ S.K a b := by
  rw [← S.union a u b le_rfl hu (huv.trans hv) le_rfl,
    ← S.union u v b hu huv hv le_rfl]
  exact fun x hx => Or.inr (Or.inl hx)

/-- Theorem A' near every slab, if Theorems A' and B hold near every slice. -/
theorem hasGens {F : CSheaf (stdHol E)}
    (hsl : ∀ t, a ≤ t → t ≤ b → HasGens F (S.K t t) ∧ HasSyz F (S.K t t)) :
    ∀ u w, a ≤ u → u ≤ w → w ≤ b → HasGens F (S.K u w) := by
  intro u w hu huw hw
  refine interval_induction huw (fun u' v' => HasGens F (S.K u' v')) ?_ ?_
  · rintro t ⟨ht, ht'⟩
    obtain ⟨⟨U, hKU, m, ν, hν⟩, -⟩ := hsl t (hu.trans ht) (ht'.trans hw)
    obtain ⟨δ, hδ, hδU⟩ := S.tube t (hu.trans ht) (ht'.trans hw) U U.isOpen hKU
    refine ⟨δ, hδ, fun u' v' hu' huv' hv' h1 h2 => ?_⟩
    exact ⟨U, hδU u' v' (hu.trans hu') huv' (hv'.trans hw) h1 h2, m, ν, hν⟩
  · intro u' v' w' hu' huv' hvw' hw' h' h''
    have ha : a ≤ u' := hu.trans hu'
    have hb : w' ≤ b := hw'.trans hw
    rw [← S.union u' v' w' ha huv' hvw' hb]
    refine hasGens_union (S.cousin u' v' w' ha huv' hvw' hb) (S.split u' v' w' ha huv' hvw' hb)
      h' h'' ?_
    rw [S.inter u' v' w' ha huv' hvw' hb]
    exact (hsl v' (ha.trans huv') (hvw'.trans hb)).2

/-- Theorem B near the whole family, for one section, if Theorem B holds near every slice and
Theorems A' and B hold for the relation sheaf of the generators near every slice. -/
theorem inSpan (hab : a ≤ b) {F : CSheaf (stdHol E)} {U : Opens E} {m : ℕ}
    {ν : Fin m → F.M U} (hν : Generates F ν) (s : F.M U) (hU : S.K a b ⊆ U)
    (hsl : ∀ t, a ≤ t → t ≤ b → HasSyz F (S.K t t))
    (hrel : ∀ t, a ≤ t → t ≤ b → HasGens (rel F ν) (S.K t t) ∧ HasSyz (rel F ν) (S.K t t)) :
    InSpan F ν s (S.K a b) := by
  refine interval_induction hab (fun u v => InSpan F ν s (S.K u v)) ?_ ?_
  · rintro t ⟨ht, ht'⟩
    obtain ⟨W, hW, hKW, c, hc⟩ :=
      hsl t ht ht' U ((S.subset ht le_rfl ht').trans hU) m ν hν s
    obtain ⟨δ, hδ, hδW⟩ := S.tube t ht ht' W W.isOpen hKW
    exact ⟨δ, hδ, fun u v hu huv hv h1 h2 => ⟨W, hW, hδW u v hu huv hv h1 h2, c, hc⟩⟩
  · intro u v w hu huv hvw hw h' h''
    rw [← S.union u v w hu huv hvw hw]
    refine inSpan_union (S.cousin u v w hu huv hvw hw) h' h'' ?_ ?_
    · rw [S.union u v w hu huv hvw hw]
      exact S.hasGens hrel u w hu (huv.trans hvw) hw
    · rw [S.inter u v w hu huv hvw hw]
      exact (hrel v (hu.trans huv) (hvw.trans hw)).2

/-- The induction step: if every coherent sheaf satisfies Theorems A' and B near every slice,
then every coherent sheaf satisfies them near the whole family. -/
theorem engine (hO : OkaProperty (stdHol E)) (hab : a ≤ b)
    (hIH : ∀ (Y : Opens E) (G : CSheaf (stdHol E)), Coherent G Y → S.K a b ⊆ Y →
      ∀ t, a ≤ t → t ≤ b → HasGens G (S.K t t) ∧ HasSyz G (S.K t t))
    {Y : Opens E} {F : CSheaf (stdHol E)} (hF : Coherent F Y) (hY : S.K a b ⊆ Y) :
    HasGens F (S.K a b) ∧ HasSyz F (S.K a b) := by
  refine ⟨S.hasGens (hIH Y F hF hY) a b le_rfl hab le_rfl, ?_⟩
  refine HasSyz.of_le hY fun U hKU hUY m ν hν s => ?_
  exact S.inSpan hab hν s hKU (fun t ht ht' => (hIH Y F hF hY t ht ht').2)
    (hIH U (rel F ν) (coherent_rel hO hF hUY ν) hKU)

end SlabFamily

end Langlands.Analysis.SeveralComplex.CartanCube
