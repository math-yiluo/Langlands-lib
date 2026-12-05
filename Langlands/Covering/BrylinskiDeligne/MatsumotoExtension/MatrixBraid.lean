import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.MatrixWeyl

/-!
# Braid relations of the simple Weyl matrices

This module proves Steinberg's Lemma 56(a) (*Lectures on Chevalley Groups*, printed p. 87)
for the matrices `n_i` of integral Chevalley data over a field, when the simple coroots span
the cocharacter lattice: the two alternating products of `n_a` and `n_c` with `m` factors
agree, where `m` is the order of `s_a s_c`.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing Matrix

universe u

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (D : ChevalleyData P b) (K : Type u) [Field K]

section SL2

variable {K}

theorem sl2_eq_diag_mul_upper (g : SpecialLinearGroup (Fin 2) K)
    (h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    ∃ (t : Kˣ) (s : K), g = sl2Diag t * sl2Upper s := by
  have hdet := g.2
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hdet
  have h00 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  refine ⟨Units.mk0 _ h00, (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0,
    ?_⟩
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, Matrix.mul_apply, Fin.sum_univ_two, h]
  all_goals field_simp
  linear_combination hdet

theorem sl2_eq_bruhat (g : SpecialLinearGroup (Fin 2) K)
    (h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    ∃ (x : K) (t : Kˣ) (y : K), g = sl2Upper x * sl2Weyl * sl2Diag t * sl2Upper y := by
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  have hc : -(g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := neg_ne_zero.mpr h
  refine ⟨(g : Matrix (Fin 2) (Fin 2) K) 0 0 / (g : Matrix (Fin 2) (Fin 2) K) 1 0, Units.mk0 _ hc,
    (g : Matrix (Fin 2) (Fin 2) K) 1 1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0, ?_⟩
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  all_goals linear_combination -hdet

/-- `diag(t, t⁻¹)` as a product of unipotent matrices. -/
theorem sl2Diag_eq_unipotent (t : Kˣ) :
    sl2Diag t = (sl2Upper (t : K) * sl2Lower (-((t⁻¹ : Kˣ) : K)) * sl2Upper (t : K)) *
      (sl2Upper (-1) * sl2Lower 1 * sl2Upper (-1)) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]

end SL2

/-! ### Root matrices and the torus -/

section RootMatrices

variable [Finite J] [P.IsReduced]

omit [Finite J] in
/-- Two root matrices with a nonzero parameter in the first are equal only for equal roots. -/
theorem root_eq_of_x_eq {j k : J} {t t' : K} (h : D.x j t = D.x k t') (ht : t ≠ 0) : j = k := by
  classical
  have := ChevalleyData.isTorsionFree_weight P
  have : HasUniqueDiv X := .of_isTorsionFree ℤ X
  have hne := D.e_one_map_ne_zero_field (K := K) j
  obtain ⟨c, d, hcd⟩ : ∃ c d, ((D.e j 1).map (Int.castRingHom K)) c d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext hall)
  simp only [Matrix.map_apply, eq_intCast] at hcd
  have hcdZ : D.e j 1 c d ≠ 0 := fun h0 => hcd (by simp [h0])
  have hw := D.e_weight j 1 c d hcdZ
  have hentry := ChevalleyData.x_apply_of_e_one_ne_zero D j t hcdZ
  by_contra hjk
  have hzero : (D.x k t' : Matrix (Fin D.n) (Fin D.n) K) c d = 0 := by
    rw [ChevalleyData.coe_x, divExp, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : D.e k m c d = 0
    · simp [Matrix.smul_apply, Matrix.map_apply, hm]
    · exfalso
      have hw' := D.e_weight k m c d hm
      rw [hw, one_smul] at hw'
      have hroot : P.root j = m • P.root k := add_left_cancel hw'
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · interval_cases m
        · rw [zero_smul] at hroot; exact P.ne_zero j hroot
        · rw [one_smul] at hroot; exact hjk (P.root.injective hroot)
      · have : Nat.AtLeastTwo m := ⟨hm2⟩
        exact P.nsmul_notMem_range_root (i := k) ⟨j, hroot⟩
  rw [← h, hentry] at hzero
  exact hcd (by simpa [ht] using hzero)

omit [Finite J] [P.IsReduced] in
theorem x_mem_posSub {j : J} (hj : b.IsPos j) (s : K) : D.x j s ∈ D.posSub K :=
  ChevalleyData.rootSub_le_rootsSub (S := {j | b.IsPos j}) hj (ChevalleyData.x_mem_rootSub j s)

omit [Finite J] [P.IsReduced] in
/-- A torus element in the positive unipotent subgroup is trivial. -/
theorem torusHom_eq_one_of_mem_posSub {χ : Multiplicative X →* Kˣ}
    (h : D.torusHom χ ∈ D.posSub K) : D.torusHom χ = 1 := by
  have hut : D.IsUT ((D.torusHom χ : GL (Fin D.n) K) : Matrix (Fin D.n) (Fin D.n) K) :=
    D.posSub_le_utSub h
  apply Units.ext
  ext c d
  rw [ChevalleyData.coe_torusHom, Units.val_one]
  by_cases hcd : c = d
  · subst hcd
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hne : ((D.torusHom χ : GL (Fin D.n) K) : Matrix (Fin D.n) (Fin D.n) K) c c ≠ 0 := by
      rw [ChevalleyData.coe_torusHom, Matrix.diagonal_apply_eq]; exact Units.ne_zero _
    rcases hut c c hne with ⟨-, h1⟩ | h1
    · rwa [ChevalleyData.coe_torusHom, Matrix.diagonal_apply_eq] at h1
    · exact absurd h1 (lt_irrefl _)
  · rw [Matrix.diagonal_apply_ne _ hcd, Matrix.one_apply_ne hcd]

omit [Finite J] [P.IsReduced] in
/-- The decomposition `B = T U⁺` is unique. -/
theorem torusHom_mul_eq_iff {χ χ' : Multiplicative X →* Kˣ} {u u' : GL (Fin D.n) K}
    (hu : u ∈ D.posSub K) (hu' : u' ∈ D.posSub K)
    (h : D.torusHom χ * u = D.torusHom χ' * u') : χ = χ' ∧ u = u' := by
  have h1 : D.torusHom (χ'⁻¹ * χ) = u' * u⁻¹ := by
    rw [map_mul, map_inv D.torusHom, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h,
      mul_inv_cancel_right]
  have h2 := torusHom_eq_one_of_mem_posSub D K
    (h1 ▸ (D.posSub K).mul_mem hu' ((D.posSub K).inv_mem hu))
  rw [h1] at h2
  have huu : u' = u := mul_inv_eq_one.mp h2
  subst huu
  exact ⟨ChevalleyData.torusHom_injective D (mul_right_cancel h), rfl⟩

omit [Finite J] [P.IsReduced] in
/-- Coroot characters of distinct simple roots are independent when the simple coroots span
the cocharacter lattice. -/
theorem corootChar_eq_one {a c : b.support} (hac : a ≠ c) (hspan : P.corootSpan ℤ = ⊤)
    {t t' : Kˣ} (h : ChevalleyData.corootChar (P := P) (a : J) t =
      ChevalleyData.corootChar (P := P) (c : J) t') : t = 1 := by
  classical
  let ω := Langlands.RootDatum.fundamentalWeightBasis P b hspan a
  have h1 := congrArg (fun χ : Multiplicative X →* Kˣ => χ (Multiplicative.ofAdd ω)) h
  simp only [ChevalleyData.corootChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
  have ha : P.toLinearMap ω (P.coroot a) = 1 := by
    simp [ω, Langlands.RootDatum.fundamentalWeightBasis_pairing]
  have hc : P.toLinearMap ω (P.coroot c) = 0 := by
    simp [ω, Langlands.RootDatum.fundamentalWeightBasis_pairing, Ne.symm hac]
  rw [ha, hc, zpow_one, zpow_zero] at h1
  exact h1

end RootMatrices

/-! ### The rank-one subgroups -/

section RankOne

variable [Finite J] [P.IsReduced]

omit [Finite J] [P.IsReduced] in
theorem φ_eq_of_lower_eq_zero (a : b.support) (g : SpecialLinearGroup (Fin 2) K)
    (h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    ∃ (t : Kˣ) (s : K), D.φ a K g =
      D.torusHom (ChevalleyData.corootChar (P := P) (a : J) t) * D.x a s := by
  obtain ⟨t, s, rfl⟩ := sl2_eq_diag_mul_upper g h
  exact ⟨t, s, by rw [map_mul, ChevalleyData.φ_sl2Diag, ChevalleyData.φ_sl2Upper]⟩

omit [Finite J] [P.IsReduced] in
theorem φ_mem_bigCell (a : b.support) (g : SpecialLinearGroup (Fin 2) K)
    (h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    ∃ b₁ ∈ D.borelSub K, ∃ b₂ ∈ D.borelSub K, D.φ a K g = b₁ * D.wn a * b₂ := by
  obtain ⟨x, t, y, rfl⟩ := sl2_eq_bruhat g h
  have hpos : b.IsPos (a : J) := RootPairing.Base.isPos_of_mem_support a.2
  refine ⟨D.x a x, D.x_mem_borelSub hpos x,
    D.torusHom (ChevalleyData.corootChar (P := P) (a : J) t) * D.x a y,
    (D.borelSub K).mul_mem (D.torusSub_le_borelSub (ChevalleyData.torusHom_mem_torusSub _))
      (D.x_mem_borelSub hpos y), ?_⟩
  rw [map_mul, map_mul, map_mul, ChevalleyData.φ_sl2Diag, ChevalleyData.φ_sl2Upper,
    ChevalleyData.φ_sl2Upper, ← ChevalleyData.wn]
  group

theorem wn_not_mem_borelSub (a : b.support) : D.wn (K := K) a ∉ D.borelSub K :=
  (D.isConcreteTits (K := K)).not_mem a

theorem wn_not_mem_torusSub (a : b.support) : D.wn (K := K) a ∉ D.torusSub K :=
  fun h => wn_not_mem_borelSub D K a (D.torusSub_le_borelSub h)

/-- An element of a rank-one subgroup that lies in `B` is a torus element times a root
element. -/
theorem φ_eq_of_mem_borelSub (a : b.support) (g : SpecialLinearGroup (Fin 2) K)
    (hB : D.φ a K g ∈ D.borelSub K) :
    ∃ (t : Kˣ) (s : K), D.φ a K g =
      D.torusHom (ChevalleyData.corootChar (P := P) (a : J) t) * D.x a s := by
  by_cases h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · exact φ_eq_of_lower_eq_zero D K a g h
  · exfalso
    have h1 := inv_mul_mem_torusSub_of_cells D K (D.weylSub K).one_mem
      (ChevalleyData.wn_mem_weylSub a) ⟨D.φ a K g, hB, 1, (D.borelSub K).one_mem, by simp⟩
      (φ_mem_bigCell D K a g h)
    rw [inv_one, one_mul] at h1
    exact wn_not_mem_torusSub D K a h1

omit [Finite J] in
/-- For distinct simple roots, `n_a⁻¹ n_c` is not a torus element. -/
theorem wn_inv_mul_wn_not_mem_torusSub {a c : b.support} (hac : a ≠ c) :
    (D.wn (K := K) a)⁻¹ * D.wn c ∉ D.torusSub K := by
  rintro ⟨χ, hχ⟩
  obtain ⟨ε, hε, h1⟩ := D.wn_conj_x (K := K) c a
  obtain ⟨ε', hε', h2⟩ := D.wn_inv_conj_x (K := K) a (P.reflectionPerm c a)
  have hconj := D.torusHom_conj_x χ a (1 : K)
  rw [hχ] at hconj
  have : (D.wn (K := K) a)⁻¹ * D.wn c * D.x (a : J) (1 : K) * ((D.wn a)⁻¹ * D.wn c)⁻¹ =
      (D.wn a)⁻¹ * (D.wn c * D.x (a : J) (1 : K) * (D.wn c)⁻¹) * D.wn a := by group
  rw [this, h1, h2] at hconj
  have hne : ((ε' : K) * ((ε : K) * 1)) ≠ 0 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  have hroot := root_eq_of_x_eq D K hconj hne
  have h3 : P.reflectionPerm c a = P.reflectionPerm a a := by
    have := congrArg (P.reflectionPerm a) hroot
    rwa [reflectionPerm_self] at this
  have h4 := congrArg P.root h3
  simp only [root_reflectionPerm, reflection_apply_root] at h4
  have hli := b.linearIndependent_pair_of_ne (R := ℤ) hac
  have h5 : (2 : ℤ) • P.root (a : J) + (-(P.pairing (a : J) c)) • P.root (c : J) = 0 := by
    have : (2 : ℤ) • P.root (a : J) + (-(P.pairing (a : J) c)) • P.root (c : J) =
        (P.root (a : J) - P.pairing (a : J) c • P.root (c : J)) - (-P.root (a : J)) := by module
    rw [this, h4, pairing_same]
    module
  exact absurd (LinearIndependent.pair_iff.1 hli _ _ h5).1 (by norm_num)

/-- Distinct simple rank-one subgroups meet trivially when the simple coroots span the
cocharacter lattice. -/
theorem eq_one_of_mem_range_φ {a c : b.support} (hac : a ≠ c) (hspan : P.corootSpan ℤ = ⊤)
    {g : GL (Fin D.n) K} (ha : g ∈ (D.φ a K).range) (hc : g ∈ (D.φ c K).range) : g = 1 := by
  obtain ⟨g₁, rfl⟩ := ha
  obtain ⟨g₂, hg₂⟩ := hc
  have hBorel : ∀ (t : Kˣ) (s : K) (e : b.support),
      D.torusHom (ChevalleyData.corootChar (P := P) (e : J) t) * D.x e s ∈ D.borelSub K :=
    fun t s e => (D.borelSub K).mul_mem (D.torusSub_le_borelSub
      (ChevalleyData.torusHom_mem_torusSub _))
      (D.x_mem_borelSub (RootPairing.Base.isPos_of_mem_support e.2) s)
  by_cases h₁ : (g₁ : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 <;>
    by_cases h₂ : (g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · obtain ⟨t, s, ht⟩ := φ_eq_of_lower_eq_zero D K a g₁ h₁
    obtain ⟨t', s', ht'⟩ := φ_eq_of_lower_eq_zero D K c g₂ h₂
    rw [ht'] at hg₂
    rw [ht] at hg₂ ⊢
    obtain ⟨hχ, hx⟩ := torusHom_mul_eq_iff D K
      (x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support c.2) s')
      (x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support a.2) s) hg₂
    have hs : s = 0 := by
      by_contra hs0
      exact hac (Subtype.ext (root_eq_of_x_eq D K hx.symm hs0))
    have ht1 : t = 1 := corootChar_eq_one K hac hspan hχ.symm
    rw [hs, ht1, ChevalleyData.x_zero, mul_one]
    have : ChevalleyData.corootChar (P := P) (a : J) (1 : Kˣ) = 1 := by
      ext x; simp [ChevalleyData.corootChar]
    rw [this, map_one]
  · exfalso
    obtain ⟨t, s, ht⟩ := φ_eq_of_lower_eq_zero D K a g₁ h₁
    have h1 := inv_mul_mem_torusSub_of_cells D K (D.weylSub K).one_mem
      (ChevalleyData.wn_mem_weylSub c) ⟨D.φ c K g₂, hg₂ ▸ ht ▸ hBorel t s a, 1,
        (D.borelSub K).one_mem, by simp⟩ (φ_mem_bigCell D K c g₂ h₂)
    rw [inv_one, one_mul] at h1
    exact wn_not_mem_torusSub D K c h1
  · exfalso
    obtain ⟨t, s, ht⟩ := φ_eq_of_lower_eq_zero D K c g₂ h₂
    have h1 := inv_mul_mem_torusSub_of_cells D K (D.weylSub K).one_mem
      (ChevalleyData.wn_mem_weylSub a) ⟨D.φ a K g₁, hg₂ ▸ ht ▸ hBorel t s c, 1,
        (D.borelSub K).one_mem, by simp⟩ (φ_mem_bigCell D K a g₁ h₁)
    rw [inv_one, one_mul] at h1
    exact wn_not_mem_torusSub D K a h1
  · exfalso
    obtain ⟨b₁, hb₁, b₂, hb₂, he₁⟩ := φ_mem_bigCell D K a g₁ h₁
    have h1 := inv_mul_mem_torusSub_of_cells D K (ChevalleyData.wn_mem_weylSub a)
      (ChevalleyData.wn_mem_weylSub c) ⟨b₁, hb₁, b₂, hb₂, he₁⟩
      (hg₂ ▸ φ_mem_bigCell D K c g₂ h₂)
    exact wn_inv_mul_wn_not_mem_torusSub D K hac h1

omit [Finite J] [P.IsReduced] in
/-- Conjugating a simple rank-one subgroup by the Weyl matrix of a word that carries its root
to `±β` lands in the rank-one subgroup of `β`. -/
theorem nword_conj_φ_mem (l : List b.support) (y β : b.support)
    (hy : wordPerm b l y = β ∨ wordPerm b l y = P.reflectionPerm β β)
    (g : SpecialLinearGroup (Fin 2) K) :
    nword D K l * D.φ y K g * (nword D K l)⁻¹ ∈ (D.φ β K).range := by
  let H : Subgroup (SpecialLinearGroup (Fin 2) K) :=
    (D.φ β K).range.comap ((MulAut.conj (nword D K l)).toMonoidHom.comp (D.φ y K))
  have hmemH : ∀ g, g ∈ H ↔ nword D K l * D.φ y K g * (nword D K l)⁻¹ ∈ (D.φ β K).range :=
    fun g => Iff.rfl
  have hW := isWeylLike_of_mem b (wordPerm_mem b l)
  have hneg : wordPerm b l (P.reflectionPerm y y) = β ∨
      wordPerm b l (P.reflectionPerm y y) = P.reflectionPerm β β := by
    rw [hW.map_reflectionPerm_self]
    rcases hy with h | h
    · exact Or.inr (by rw [h])
    · left
      rw [h]
      apply P.root.injective
      simp only [root_reflectionPerm, reflection_apply_self, reflection_reflectionPerm,
        LinearEquiv.mul_apply, map_neg, neg_neg]
  have hx : ∀ (j : J), (wordPerm b l j = β ∨ wordPerm b l j = P.reflectionPerm β β) →
      ∀ s : K, nword D K l * D.x j s * (nword D K l)⁻¹ ∈ (D.φ β K).range := by
    intro j hj s
    obtain ⟨c, -, hc⟩ := nword_conj_x D K l j
    rw [hc s]
    rcases hj with h | h
    · exact ⟨sl2Upper (c * s), by rw [ChevalleyData.φ_sl2Upper, h]⟩
    · exact ⟨sl2Lower (c * s), by rw [ChevalleyData.φ_sl2Lower, h]⟩
  have hup : ∀ s, sl2Upper s ∈ H := fun s => by
    rw [hmemH, ChevalleyData.φ_sl2Upper]; exact hx y hy s
  have hlow : ∀ s, sl2Lower s ∈ H := fun s => by
    rw [hmemH, ChevalleyData.φ_sl2Lower]; exact hx _ hneg s
  have hdiag : ∀ t, sl2Diag t ∈ H := fun t => by
    rw [sl2Diag_eq_unipotent]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hup _) (hlow _)) (hup _))
      (H.mul_mem (H.mul_mem (hup _) (hlow _)) (hup _))
  have hweyl : sl2Weyl ∈ H := by
    rw [sl2Weyl_eq]
    exact H.mul_mem (H.mul_mem (hup _) (hlow _)) (hup _)
  rw [← hmemH]
  by_cases h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · obtain ⟨t, s, rfl⟩ := sl2_eq_diag_mul_upper g h
    exact H.mul_mem (hdiag t) (hup s)
  · obtain ⟨x, t, y', rfl⟩ := sl2_eq_bruhat g h
    exact H.mul_mem (H.mul_mem (H.mul_mem (hup x) hweyl) (hdiag t)) (hup y')


end RankOne

/-! ### The braid relations -/

section Braid

variable [Finite J] [P.IsReduced]

/-- **Steinberg's Lemma 56(a).** The simple Weyl matrices satisfy the braid relations when
the simple coroots span the cocharacter lattice. -/
theorem nword_alternatingWord_braidLen (hspan : P.corootSpan ℤ = ⊤) (a c : b.support) :
    nword D K (CoxeterSystem.alternatingWord a c (braidLen b a c)) =
      nword D K (CoxeterSystem.alternatingWord c a (braidLen b a c)) := by
  have := ChevalleyData.isTorsionFree_weight P
  by_cases hac : a = c
  · subst hac; rfl
  have hm : 2 ≤ braidLen b a c := by
    unfold braidLen; split_ifs <;> omega
  obtain ⟨k, hk⟩ : ∃ k, braidLen b a c = k + 1 := ⟨braidLen b a c - 1, by omega⟩
  have hW := wordPerm_alternatingWord_braidLen b a c
  rw [hk] at hW ⊢
  set u := CoxeterSystem.alternatingWord c a k
  set v := CoxeterSystem.alternatingWord a c k
  set fx : b.support := if Even k then c else a
  set fy : b.support := if Even k then a else c
  have hx1 : CoxeterSystem.alternatingWord a c (k + 1) = u ++ [c] := by
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append]
  have hx2 : CoxeterSystem.alternatingWord a c (k + 1) = fx :: v :=
    CoxeterSystem.alternatingWord_succ' a c k
  have hy1 : CoxeterSystem.alternatingWord c a (k + 1) = v ++ [a] := by
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append]
  have hy2 : CoxeterSystem.alternatingWord c a (k + 1) = fy :: u :=
    CoxeterSystem.alternatingWord_succ' c a k
  -- the roots carried by the prefixes
  have hσu : wordPerm b u c = fy ∨ wordPerm b u c = P.reflectionPerm fy fy := by
    have h1 : wordPerm b u * simplePerm b c = simplePerm b fy * wordPerm b u := by
      have := hW; rw [hx1, hy2] at this; simpa [wordPerm] using this
    have hconj := (isWeylLike_of_mem b (wordPerm_mem b u)).conj c
    have h2 : P.reflectionPerm (fy : J) = P.reflectionPerm (wordPerm b u c) := by
      rw [← hconj]
      rw [show wordPerm b u * P.reflectionPerm (c : J) = simplePerm b fy * wordPerm b u from h1]
      group
    exact eq_or_eq_neg_of_reflectionPerm_eq h2
  have hσv : wordPerm b v a = fx ∨ wordPerm b v a = P.reflectionPerm fx fx := by
    have h1 : simplePerm b fx * wordPerm b v = wordPerm b v * simplePerm b a := by
      have := hW; rw [hx2, hy1] at this; simpa [wordPerm] using this
    have hconj := (isWeylLike_of_mem b (wordPerm_mem b v)).conj a
    have h2 : P.reflectionPerm (fx : J) = P.reflectionPerm (wordPerm b v a) := by
      rw [← hconj]
      rw [show wordPerm b v * P.reflectionPerm (a : J) = simplePerm b fx * wordPerm b v from
        h1.symm]
      group
    exact eq_or_eq_neg_of_reflectionPerm_eq h2
  -- the matrix identity
  set Xm := nword D K (CoxeterSystem.alternatingWord a c (k + 1))
  set Ym := nword D K (CoxeterSystem.alternatingWord c a (k + 1))
  have hX1 : Xm = nword D K u * D.wn c := by simp [Xm, hx1]
  have hX2 : Xm = D.wn fx * nword D K v := by simp [Xm, hx2]
  have hY1 : Ym = nword D K v * D.wn a := by simp [Ym, hy1]
  have hY2 : Ym = D.wn fy * nword D K u := by simp [Ym, hy2]
  have hZy : Xm * Ym⁻¹ ∈ (D.φ fy K).range := by
    have : Xm * Ym⁻¹ = (nword D K u * D.φ c K sl2Weyl * (nword D K u)⁻¹) *
        (D.φ fy K sl2Weyl)⁻¹ := by
      rw [hX1, hY2, ← ChevalleyData.wn, ← ChevalleyData.wn]; group
    rw [this]
    exact Subgroup.mul_mem _ (nword_conj_φ_mem D K u c fy hσu sl2Weyl)
      (Subgroup.inv_mem _ ⟨sl2Weyl, rfl⟩)
  have hZx : Xm * Ym⁻¹ ∈ (D.φ fx K).range := by
    have : Xm * Ym⁻¹ = D.φ fx K sl2Weyl *
        (nword D K v * D.φ a K sl2Weyl⁻¹ * (nword D K v)⁻¹) := by
      rw [hX2, hY1, map_inv, ← ChevalleyData.wn, ← ChevalleyData.wn]; group
    rw [this]
    exact Subgroup.mul_mem _ ⟨sl2Weyl, rfl⟩ (nword_conj_φ_mem D K v a fx hσv _)
  have hZ : Xm * Ym⁻¹ = 1 := by
    by_cases he : Even k
    · simp only [fx, fy, he, ite_true] at hZx hZy
      exact eq_one_of_mem_range_φ D K hac hspan hZy hZx
    · simp only [fx, fy, he, ite_false] at hZx hZy
      exact eq_one_of_mem_range_φ D K hac hspan hZx hZy
  exact mul_inv_eq_one.mp hZ

/-- The braid relations of the simple Weyl matrices, in the form used for reduced words. -/
theorem satisfiesBraidRelations_wn (hspan : P.corootSpan ℤ = ⊤) :
    Langlands.Group.SatisfiesBraidRelations (wsimple b) (fun i => D.wn (K := K) i) := by
  have := ChevalleyData.isTorsionFree_weight P
  apply satisfiesBraidRelations_of
  intro a c _
  exact nword_alternatingWord_braidLen D K hspan a c

end Braid

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
