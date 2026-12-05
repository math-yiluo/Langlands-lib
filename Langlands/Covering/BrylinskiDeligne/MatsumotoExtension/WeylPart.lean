import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.MatrixBraid

/-!
# The Weyl element of a point of the torus normalizer

Every element of the group `N = ⟨T, n_i⟩` of a Chevalley group is a torus element times the
product of the simple Weyl matrices along a word. The permutation of the roots given by the
word depends only on the element; it is the Weyl element of the point. With the braid
relations of the `n_i`, evaluating reduced words gives a section of `N → W` (Tits's section).
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (D : ChevalleyData P b) (K : Type u) [Field K]

section WeylPart

variable [P.IsReduced]

omit [P.IsReduced] in
theorem corootChar_neg_one_inv (i : J) :
    (ChevalleyData.corootChar (P := P) i (-1 : Kˣ))⁻¹ = ChevalleyData.corootChar (P := P) i (-1) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.inv_apply]
  change ((-1 : Kˣ) ^ P.toLinearMap x.toAdd (P.coroot i))⁻¹ =
    (-1 : Kˣ) ^ P.toLinearMap x.toAdd (P.coroot i)
  rw [← inv_zpow, inv_neg_one]

omit [P.IsReduced] in
theorem wn_inv_eq (i : b.support) :
    (D.wn (K := K) i)⁻¹ =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-1 : Kˣ)) * D.wn i := by
  have h := D.wn_mul_self (K := K) i
  calc (D.wn (K := K) i)⁻¹ = (D.wn i * D.wn i)⁻¹ * D.wn i := by group
    _ = (D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-1 : Kˣ)))⁻¹ * D.wn i := by rw [h]
    _ = _ := by rw [← map_inv, corootChar_neg_one_inv]

omit [P.IsReduced] in
theorem nword_mul_torusHom (l : List b.support) (χ : Multiplicative X →* Kˣ) :
    ∃ ψ : Multiplicative X →* Kˣ, nword D K l * D.torusHom χ = D.torusHom ψ * nword D K l := by
  induction l generalizing χ with
  | nil => exact ⟨χ, by simp⟩
  | cons i l ih =>
    obtain ⟨ψ, hψ⟩ := ih χ
    refine ⟨ChevalleyData.reflectChar (P := P) (i : J) ψ, ?_⟩
    rw [nword_cons, mul_assoc, hψ, ← mul_assoc, D.wn_mul_torusHom, mul_assoc]

omit [P.IsReduced] in
/-- Every element of `N` is a torus element times a word in the simple Weyl matrices. -/
theorem exists_torusHom_mul_nword {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) :
    ∃ (χ : Multiplicative X →* Kˣ) (l : List b.support), n = D.torusHom χ * nword D K l := by
  induction hn using Subgroup.closure_induction'' with
  | mem x hx =>
    rcases hx with ⟨χ, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨χ, [], by simp⟩
    · exact ⟨1, [i], by simp⟩
  | inv_mem x hx =>
    rcases hx with ⟨χ, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨χ⁻¹, [], by rw [nword_nil, mul_one]; exact (map_inv D.torusHom χ).symm⟩
    · exact ⟨ChevalleyData.corootChar (P := P) (i : J) (-1 : Kˣ), [i], by
        rw [wn_inv_eq]; simp⟩
  | one => exact ⟨1, [], by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨χ, l, rfl⟩ := hx
    obtain ⟨χ', l', rfl⟩ := hy
    obtain ⟨ψ, hψ⟩ := nword_mul_torusHom D K l χ'
    refine ⟨χ * ψ, l ++ l', ?_⟩
    rw [nword_append, map_mul, mul_assoc, ← mul_assoc (nword D K l), hψ]
    group

omit [P.IsReduced] in
/-- Conjugation by a torus element times a word permutes root matrices along the word. -/
theorem torusHom_mul_nword_conj_x (χ : Multiplicative X →* Kˣ) (l : List b.support) (j : J) :
    ∃ c : K, c ≠ 0 ∧ ∀ s : K, (D.torusHom χ * nword D K l) * D.x j s *
      (D.torusHom χ * nword D K l)⁻¹ = D.x (wordPerm b l j) (c * s) := by
  obtain ⟨c, hc, h⟩ := nword_conj_x D K l j
  refine ⟨((χ (Multiplicative.ofAdd (P.root (wordPerm b l j))) : Kˣ) : K) * c, ?_, fun s => ?_⟩
  · refine mul_ne_zero (Units.ne_zero _) ?_
    rcases hc with rfl | rfl <;> norm_num
  · rw [mul_inv_rev, show D.torusHom χ * nword D K l * D.x j s * ((nword D K l)⁻¹ *
        (D.torusHom χ)⁻¹) = D.torusHom χ * (nword D K l * D.x j s * (nword D K l)⁻¹) *
        (D.torusHom χ)⁻¹ by group, h, D.torusHom_conj_x, mul_assoc]

/-- The permutation of the roots attached to a point of `N` does not depend on the word. -/
theorem wordPerm_eq_of_torusHom_mul_nword_eq {χ χ' : Multiplicative X →* Kˣ}
    {l l' : List b.support} (h : D.torusHom χ * nword D K l = D.torusHom χ' * nword D K l') :
    wordPerm b l = wordPerm b l' := by
  ext j
  obtain ⟨c, hc, hcj⟩ := torusHom_mul_nword_conj_x D K χ l j
  obtain ⟨c', -, hcj'⟩ := torusHom_mul_nword_conj_x D K χ' l' j
  have h1 := hcj 1
  rw [h, hcj'] at h1
  exact root_eq_of_x_eq D K h1.symm (by simpa using hc)

open Classical in
/-- The Weyl element of a point of `N` (and `1` outside `N`). -/
def weylPart (n : GL (Fin D.n) K) : weylPerms b :=
  if hn : n ∈ D.weylSub K then
    ⟨wordPerm b (Classical.choose (Classical.choose_spec (exists_torusHom_mul_nword D K hn))),
      wordPerm_mem b _⟩
  else 1

theorem weylPart_eq {n : GL (Fin D.n) K} {χ : Multiplicative X →* Kˣ} {l : List b.support}
    (h : n = D.torusHom χ * nword D K l) : (weylPart D K n : Equiv.Perm J) = wordPerm b l := by
  have hn : n ∈ D.weylSub K := h ▸ (D.weylSub K).mul_mem
    (D.torusSub_le_weylSub (ChevalleyData.torusHom_mem_torusSub χ)) (nword_mem D K l)
  simp only [weylPart, hn, ↓reduceDIte]
  apply wordPerm_eq_of_torusHom_mul_nword_eq D K
  exact (Classical.choose_spec (Classical.choose_spec (exists_torusHom_mul_nword D K hn))).symm.trans h

theorem weylPart_nword (l : List b.support) :
    (weylPart D K (nword D K l) : Equiv.Perm J) = wordPerm b l :=
  weylPart_eq D K (χ := 1) (by simp)

theorem weylPart_torusHom (χ : Multiplicative X →* Kˣ) : weylPart D K (D.torusHom χ) = 1 :=
  Subtype.ext (weylPart_eq D K (χ := χ) (l := []) (by simp))

theorem weylPart_wn (i : b.support) : weylPart D K (D.wn i) = wsimple b i :=
  Subtype.ext ((weylPart_eq D K (χ := 1) (l := [i]) (by simp)).trans (by simp [wsimple]))

theorem weylPart_mul {n m : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (hm : m ∈ D.weylSub K) :
    weylPart D K (n * m) = weylPart D K n * weylPart D K m := by
  obtain ⟨χ, l, rfl⟩ := exists_torusHom_mul_nword D K hn
  obtain ⟨χ', l', rfl⟩ := exists_torusHom_mul_nword D K hm
  obtain ⟨ψ, hψ⟩ := nword_mul_torusHom D K l χ'
  apply Subtype.ext
  rw [Subgroup.coe_mul, weylPart_eq D K rfl, weylPart_eq D K rfl,
    weylPart_eq D K (χ := χ * ψ) (l := l ++ l') (by
      rw [nword_append, map_mul, mul_assoc, ← mul_assoc (nword D K l), hψ]; group),
    wordPerm_append]

theorem weylPart_inv {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) :
    weylPart D K n⁻¹ = (weylPart D K n)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← weylPart_mul D K ((D.weylSub K).inv_mem hn) hn, inv_mul_cancel,
    ← map_one D.torusHom, weylPart_torusHom]

/-- Conjugation by a point of `N` permutes root matrices along its Weyl element. -/
theorem weylSub_conj_x {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (j : J) :
    ∃ c : K, c ≠ 0 ∧ ∀ s : K,
      n * D.x j s * n⁻¹ = D.x ((weylPart D K n : Equiv.Perm J) j) (c * s) := by
  obtain ⟨χ, l, rfl⟩ := exists_torusHom_mul_nword D K hn
  rw [weylPart_eq D K rfl]
  exact torusHom_mul_nword_conj_x D K χ l j

theorem weylSub_inv_conj_x {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (j : J) :
    ∃ c : K, c ≠ 0 ∧ ∀ s : K,
      n⁻¹ * D.x j s * n = D.x ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) j) (c * s) := by
  obtain ⟨c, hc, h⟩ := weylSub_conj_x D K ((D.weylSub K).inv_mem hn) j
  rw [weylPart_inv D K hn, inv_inv] at h
  exact ⟨c, hc, h⟩

variable [Finite J] in
/-- A point of `N` whose Weyl element is trivial lies in the torus. -/
theorem mem_torusSub_of_weylPart_eq_one {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K)
    (h : weylPart D K n = 1) : n ∈ D.torusSub K := by
  apply mem_torusSub_of_forall_conj D K hn
  intro i s
  obtain ⟨c, -, hc⟩ := weylSub_inv_conj_x D K hn i
  rw [hc, h]
  exact x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support i.2) _

variable [Finite J] in
theorem weylPart_eq_iff {n m : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (hm : m ∈ D.weylSub K) :
    weylPart D K n = weylPart D K m ↔ n⁻¹ * m ∈ D.torusSub K := by
  constructor
  · intro h
    apply mem_torusSub_of_weylPart_eq_one D K ((D.weylSub K).mul_mem ((D.weylSub K).inv_mem hn) hm)
    rw [weylPart_mul D K ((D.weylSub K).inv_mem hn) hm, weylPart_inv D K hn, h, inv_mul_cancel]
  · rintro ⟨χ, hχ⟩
    have : m = n * D.torusHom χ := by rw [hχ]; group
    rw [this, weylPart_mul D K hn (D.torusSub_le_weylSub (ChevalleyData.torusHom_mem_torusSub χ)),
      weylPart_torusHom, mul_one]

omit [P.IsReduced] in
/-- A root matrix of a positive root lies in `U⁺`; one of a negative root does not, unless
trivial. -/
theorem x_mem_posSub_iff {j : J} {s : K} (hs : s ≠ 0) : D.x j s ∈ D.posSub K ↔ b.IsPos j := by
  constructor
  · intro h
    by_contra hneg
    have hℓ : D.ℓ (P.root j) < 0 := by
      have := D.ℓ_root_ne_zero j
      rcases lt_or_gt_of_ne this with h1 | h1
      · exact h1
      · exact absurd ((D.isPos_iff_ℓ_pos j).2 h1) hneg
    exact D.x_not_mem_btSub_of_neg hℓ hs (D.borelSub_le_btSub (D.posSub_le_borelSub h))
  · intro h; exact x_mem_posSub D K h s

/-- **Root criterion.** A point of `N` conjugates the root group of a simple root `α` into `U⁺`
exactly when its inverse Weyl element sends `α` to a positive root. -/
theorem inv_conj_x_mem_posSub_iff {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) (i : b.support) :
    (∀ s : K, n⁻¹ * D.x i s * n ∈ D.posSub K) ↔
      b.IsPos ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) (i : J)) := by
  obtain ⟨c, hc, h⟩ := weylSub_inv_conj_x D K hn i
  constructor
  · intro hs
    have := hs 1
    rw [h] at this
    exact (x_mem_posSub_iff D K (by simpa using hc)).1 this
  · intro hpos s
    rw [h]
    exact x_mem_posSub D K hpos _

end WeylPart

/-! ### Tits's section -/

section TitsSection

variable [Finite J] [P.IsReduced]

/-- Tits's section: the product of the simple Weyl matrices along a reduced word. -/
def nsec (σ : weylPerms b) : GL (Fin D.n) K := nword D K (reducedWord b σ)

theorem nsec_mem (σ : weylPerms b) : nsec D K σ ∈ D.weylSub K := nword_mem D K _

theorem weylPart_nsec (σ : weylPerms b) : weylPart D K (nsec D K σ) = σ :=
  Subtype.ext ((weylPart_nword D K _).trans (wordPerm_reducedWord b σ))

theorem nsec_eq_braidSection (σ : weylPerms b) :
    nsec D K σ = braidSection b (fun i => D.wn (K := K) i) σ := rfl

variable (hspan : P.corootSpan ℤ = ⊤)
include hspan

theorem nsec_eq_nword (σ : weylPerms b) (l : List b.support) (hl : wordPerm b l = σ)
    (hlen : l.length = invCount b (σ : Equiv.Perm J)) : nsec D K σ = nword D K l := by
  have := ChevalleyData.isTorsionFree_weight P
  rw [nsec_eq_braidSection, braidSection_eq b (satisfiesBraidRelations_wn D K hspan) σ l hl hlen]
  rfl

theorem nsec_one : nsec D K (1 : weylPerms b) = 1 :=
  nsec_eq_nword D K hspan 1 [] rfl (by simp [invCount])

theorem nsec_simple_mul (σ : weylPerms b) (i : b.support)
    (h : b.IsPos ((σ : Equiv.Perm J)⁻¹ i)) :
    nsec D K (wsimple b i * σ) = D.wn i * nsec D K σ := by
  have := ChevalleyData.isTorsionFree_weight P
  rw [nsec_eq_braidSection, nsec_eq_braidSection,
    braidSection_simple_mul b (satisfiesBraidRelations_wn D K hspan) σ i h]

theorem nsec_mul_simple (σ : weylPerms b) (i : b.support) (h : b.IsPos ((σ : Equiv.Perm J) i)) :
    nsec D K (σ * wsimple b i) = nsec D K σ * D.wn i := by
  have := ChevalleyData.isTorsionFree_weight P
  rw [nsec_eq_braidSection, nsec_eq_braidSection,
    braidSection_mul_simple b (satisfiesBraidRelations_wn D K hspan) σ i h]

omit hspan in
/-- Every point of `N` is a torus element times the section at its Weyl element. -/
theorem mul_nsec_inv_mem_torusSub {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) :
    n * (nsec D K (weylPart D K n))⁻¹ ∈ D.torusSub K := by
  have h := (weylPart_eq_iff D K (nsec_mem D K (weylPart D K n)) hn).1
    (weylPart_nsec D K (weylPart D K n))
  have : n * (nsec D K (weylPart D K n))⁻¹ =
      (nsec D K (weylPart D K n)) * ((nsec D K (weylPart D K n))⁻¹ * n) *
        (nsec D K (weylPart D K n))⁻¹ := by group
  rw [this]
  exact D.conj_mem_torusSub_of_mem_weylSub (nsec_mem D K _) h

end TitsSection

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
