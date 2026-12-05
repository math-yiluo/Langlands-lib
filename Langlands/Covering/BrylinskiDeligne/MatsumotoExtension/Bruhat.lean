import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.WeylPart
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The Bruhat decomposition `G = ⊔ U n U` of a Chevalley group

Every element of the Chevalley group of integral Chevalley data over a field is `u n u'`
with `u, u' ∈ U⁺` and `n ∈ N`, and `n` is unique (Steinberg, *Lectures on Chevalley Groups*,
Theorem 4'). Uniqueness up to the torus comes from the disjointness of the Bruhat cells of the
Tits system; the torus factor is trivial because a matrix conjugate to a unitriangular matrix
has characteristic polynomial `(X - 1)^n`, while the characteristic polynomial of a torus
element times a unitriangular matrix is that of the torus element.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing Matrix Polynomial

universe u

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (D : ChevalleyData P b) (K : Type u) [Field K]

section Charpoly

variable {D K}

theorem utSub_diag {g : GL (Fin D.n) K} (hg : g ∈ D.utSub) (c : Fin D.n) :
    (g : Matrix (Fin D.n) (Fin D.n) K) c c = 1 := by
  have hg' : g⁻¹ ∈ D.utSub := D.utSub.inv_mem hg
  have h1 : ((g * g⁻¹ : GL (Fin D.n) K) : Matrix (Fin D.n) (Fin D.n) K) c c = 1 := by
    simp
  rw [Units.val_mul, Matrix.mul_apply] at h1
  rw [Finset.sum_eq_single c] at h1
  · have hne : (g : Matrix (Fin D.n) (Fin D.n) K) c c ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    rcases hg c c hne with ⟨-, h⟩ | h
    · exact h
    · exact absurd h (lt_irrefl _)
  · intro e _ hec
    by_cases h1 : (g : Matrix (Fin D.n) (Fin D.n) K) c e = 0
    · rw [h1, zero_mul]
    · by_cases h2 : ((g⁻¹ : GL (Fin D.n) K) : Matrix (Fin D.n) (Fin D.n) K) e c = 0
      · rw [h2, mul_zero]
      · exfalso
        rcases hg c e h1 with ⟨hce, -⟩ | hlt1
        · exact hec hce.symm
        rcases hg' e c h2 with ⟨hec', -⟩ | hlt2
        · exact hec hec'
        · exact lt_asymm hlt1 hlt2
  · simp

theorem utSub_offdiag {g : GL (Fin D.n) K} (hg : g ∈ D.utSub) {c d : Fin D.n} (hcd : c ≠ d)
    (hℓ : D.ℓ (D.wt c) = D.ℓ (D.wt d)) : (g : Matrix (Fin D.n) (Fin D.n) K) c d = 0 := by
  by_contra hne
  rcases hg c d hne with ⟨h, -⟩ | h
  · exact hcd h
  · rw [hℓ] at h; exact lt_irrefl _ h

/-- Two block-triangular matrices with the same diagonal blocks have the same characteristic
polynomial. -/
theorem charpoly_eq_of_blocks {M M' : Matrix (Fin D.n) (Fin D.n) K}
    (hM : M.BlockTriangular D.blockFn) (hM' : M'.BlockTriangular D.blockFn)
    (h : ∀ c d, D.ℓ (D.wt c) = D.ℓ (D.wt d) → M c d = M' c d) : M.charpoly = M'.charpoly := by
  rw [hM.charpoly, hM'.charpoly]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext ⟨c, hc⟩ ⟨d, hd⟩
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
  apply h
  have : D.blockFn c = D.blockFn d := hc.trans hd.symm
  simpa [ChevalleyData.blockFn] using this

/-- A torus element times a unitriangular matrix conjugate to a unitriangular matrix is
unitriangular: its torus factor is trivial. -/
theorem torusHom_eq_one_of_conj {n x w : GL (Fin D.n) K} {χ : Multiplicative X →* Kˣ}
    (hx : x ∈ D.posSub K) (hw : w ∈ D.posSub K) (h : n⁻¹ * x * n = D.torusHom χ * w) :
    D.torusHom χ = 1 := by
  classical
  have hxut : x ∈ D.utSub := D.posSub_le_utSub hx
  have hwut : w ∈ D.utSub := D.posSub_le_utSub hw
  have hxB : (x : Matrix (Fin D.n) (Fin D.n) K).BlockTriangular D.blockFn :=
    D.borelSub_le_btSub (D.posSub_le_borelSub hx)
  have hMB : ((D.torusHom χ * w : GL (Fin D.n) K) : Matrix (Fin D.n) (Fin D.n) K).BlockTriangular
      D.blockFn :=
    D.borelSub_le_btSub ((D.borelSub K).mul_mem
      (D.torusSub_le_borelSub (ChevalleyData.torusHom_mem_torusSub χ)) (D.posSub_le_borelSub hw))
  let d : Fin D.n → K := fun c => ((χ (Multiplicative.ofAdd (D.wt c)) : Kˣ) : K)
  have hdB : (Matrix.diagonal d).BlockTriangular D.blockFn := by
    intro c e hce
    rw [Matrix.diagonal_apply_ne]
    rintro rfl; exact lt_irrefl _ hce
  have h1B : (1 : Matrix (Fin D.n) (Fin D.n) K).BlockTriangular D.blockFn := by
    intro c e hce
    rw [Matrix.one_apply_ne]
    rintro rfl; exact lt_irrefl _ hce
  have hcp1 : ((D.torusHom χ * w : GL (Fin D.n) K) : Matrix (Fin D.n) (Fin D.n) K).charpoly =
      (Matrix.diagonal d).charpoly := by
    apply charpoly_eq_of_blocks hMB hdB
    intro c e hℓ
    rw [Units.val_mul, ChevalleyData.coe_torusHom, Matrix.diagonal_mul]
    by_cases hce : c = e
    · subst hce; rw [utSub_diag hwut, mul_one, Matrix.diagonal_apply_eq]
    · rw [utSub_offdiag hwut hce hℓ, mul_zero, Matrix.diagonal_apply_ne _ hce]
  have hcp2 : (x : Matrix (Fin D.n) (Fin D.n) K).charpoly = (1 : Matrix (Fin D.n) (Fin D.n) K).charpoly := by
    apply charpoly_eq_of_blocks hxB h1B
    intro c e hℓ
    by_cases hce : c = e
    · subst hce; rw [utSub_diag hxut, Matrix.one_apply_eq]
    · rw [utSub_offdiag hxut hce hℓ, Matrix.one_apply_ne hce]
  have hcp3 : ((n⁻¹ * x * n : GL (Fin D.n) K) : Matrix (Fin D.n) (Fin D.n) K).charpoly =
      (x : Matrix (Fin D.n) (Fin D.n) K).charpoly := by
    simp [Units.val_mul]
  rw [h, hcp1, hcp2, Matrix.charpoly_diagonal, Matrix.charpoly_one] at hcp3
  have hd1 : ∀ c, d c = 1 := by
    intro c
    have := congrArg (Polynomial.eval (d c)) hcp3
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one] at this
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (sub_self _)] at this
    have h2 := (pow_eq_zero_iff (n := Fintype.card (Fin D.n)) (by
      simp only [Fintype.card_fin]; exact Nat.pos_iff_ne_zero.mp (Fin.pos c))).mp this.symm
    exact sub_eq_zero.mp h2
  apply Units.ext
  rw [ChevalleyData.coe_torusHom, Units.val_one]
  ext c e
  by_cases hce : c = e
  · subst hce; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact hd1 c
  · rw [Matrix.diagonal_apply_ne _ hce, Matrix.one_apply_ne hce]

end Charpoly

/-! ### Existence and uniqueness -/

section Decomposition

variable [Finite J] [P.IsReduced]

omit [Finite J] [P.IsReduced] in
theorem posSub_le_chevSub : D.posSub K ≤ D.chevSub K :=
  (D.posSub_le_borelSub).trans D.borelSub_le_chevSub

omit [Finite J] [P.IsReduced] in
theorem torusSub_le_chevSub : D.torusSub K ≤ D.chevSub K :=
  (D.torusSub_le_borelSub).trans D.borelSub_le_chevSub

/-- **Bruhat decomposition** `G = U N U`. -/
theorem exists_bruhat {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) :
    ∃ u ∈ D.posSub K, ∃ n ∈ D.weylSub K, ∃ u' ∈ D.posSub K, g = u * n * u' := by
  obtain ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩ := exists_mem_cell D K hg
  obtain ⟨t₁, ht₁, u₁, hu₁, rfl⟩ := ChevalleyData.mem_borelSub.1 hb₁
  obtain ⟨t₂, ht₂, u₂, hu₂, rfl⟩ := ChevalleyData.mem_borelSub.1 hb₂
  refine ⟨t₁ * u₁ * t₁⁻¹, (Subgroup.mem_normalizer_iff.1
      (D.torusSub_le_normalizer _ ht₁) u₁).1 hu₁, t₁ * n * t₂,
    (D.weylSub K).mul_mem ((D.weylSub K).mul_mem (D.torusSub_le_weylSub ht₁) hn)
      (D.torusSub_le_weylSub ht₂), u₂, hu₂, by group⟩

/-- **Uniqueness of the `N`-component** in `G = U N U`. -/
theorem bruhat_unique {u n u' v m v' : GL (Fin D.n) K} (hu : u ∈ D.posSub K)
    (hn : n ∈ D.weylSub K) (hu' : u' ∈ D.posSub K) (hv : v ∈ D.posSub K)
    (hm : m ∈ D.weylSub K) (hv' : v' ∈ D.posSub K) (h : u * n * u' = v * m * v') : n = m := by
  have ht := inv_mul_mem_torusSub_of_cells D K hn hm (g := u * n * u')
    ⟨u, D.posSub_le_borelSub hu, u', D.posSub_le_borelSub hu', rfl⟩
    ⟨v, D.posSub_le_borelSub hv, v', D.posSub_le_borelSub hv', h⟩
  obtain ⟨χ, hχ⟩ := ht
  have hm' : m = n * D.torusHom χ := by rw [hχ]; group
  have key : n⁻¹ * (v⁻¹ * u) * n = D.torusHom χ * (v' * u'⁻¹) := by
    rw [hχ]
    calc n⁻¹ * (v⁻¹ * u) * n = n⁻¹ * v⁻¹ * (u * n * u') * u'⁻¹ := by group
      _ = n⁻¹ * v⁻¹ * (v * m * v') * u'⁻¹ := by rw [h]
      _ = n⁻¹ * m * (v' * u'⁻¹) := by group
  have h1 := torusHom_eq_one_of_conj ((D.posSub K).mul_mem ((D.posSub K).inv_mem hv) hu)
    ((D.posSub K).mul_mem hv' ((D.posSub K).inv_mem hu')) key
  rw [hm', h1, mul_one]

open Classical in
/-- The `N`-component of an element of the Chevalley group (and `1` outside it). -/
def bruhatN (g : GL (Fin D.n) K) : GL (Fin D.n) K :=
  if hg : g ∈ D.chevSub K then
    Classical.choose (Classical.choose_spec (exists_bruhat D K hg)).2
  else 1

theorem bruhatN_spec {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) :
    bruhatN D K g ∈ D.weylSub K ∧
      ∃ u ∈ D.posSub K, ∃ u' ∈ D.posSub K, g = u * bruhatN D K g * u' := by
  simp only [bruhatN, hg, ↓reduceDIte]
  obtain ⟨hu, hn⟩ := Classical.choose_spec (exists_bruhat D K hg)
  obtain ⟨hn, u', hu', he⟩ := Classical.choose_spec hn
  exact ⟨hn, _, hu, u', hu', he⟩

theorem bruhatN_mem {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) : bruhatN D K g ∈ D.weylSub K :=
  (bruhatN_spec D K hg).1

/-- Characterization of the `N`-component. -/
theorem bruhatN_eq {g u n u' : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (hn : n ∈ D.weylSub K)
    (hu' : u' ∈ D.posSub K) (h : g = u * n * u') : bruhatN D K g = n := by
  have hg : g ∈ D.chevSub K := h ▸ (D.chevSub K).mul_mem ((D.chevSub K).mul_mem
    (posSub_le_chevSub D K hu) (D.weylSub_le_chevSub hn)) (posSub_le_chevSub D K hu')
  obtain ⟨hn', v, hv, v', hv', he⟩ := bruhatN_spec D K hg
  exact (bruhat_unique D K hv hn' hv' hu hn hu' (he.symm.trans h))

theorem bruhatN_of_mem_weylSub {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) :
    bruhatN D K n = n :=
  bruhatN_eq D K (D.posSub K).one_mem hn (D.posSub K).one_mem (by simp)

theorem bruhatN_pos_mul {u g : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (hg : g ∈ D.chevSub K) :
    bruhatN D K (u * g) = bruhatN D K g := by
  obtain ⟨hn, v, hv, v', hv', he⟩ := bruhatN_spec D K hg
  exact bruhatN_eq D K ((D.posSub K).mul_mem hu hv) hn hv' (by (conv_lhs => rw [he]); group)

theorem bruhatN_mul_pos {u g : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (hg : g ∈ D.chevSub K) :
    bruhatN D K (g * u) = bruhatN D K g := by
  obtain ⟨hn, v, hv, v', hv', he⟩ := bruhatN_spec D K hg
  exact bruhatN_eq D K hv hn ((D.posSub K).mul_mem hv' hu) (by (conv_lhs => rw [he]); group)

theorem bruhatN_torus_mul {t g : GL (Fin D.n) K} (ht : t ∈ D.torusSub K) (hg : g ∈ D.chevSub K) :
    bruhatN D K (t * g) = t * bruhatN D K g := by
  obtain ⟨hn, v, hv, v', hv', he⟩ := bruhatN_spec D K hg
  refine bruhatN_eq D K ((Subgroup.mem_normalizer_iff.1 (D.torusSub_le_normalizer _ ht) v).1 hv)
    ((D.weylSub K).mul_mem (D.torusSub_le_weylSub ht) hn) hv' (by (conv_lhs => rw [he]); group)

theorem bruhatN_mul_torus {t g : GL (Fin D.n) K} (ht : t ∈ D.torusSub K) (hg : g ∈ D.chevSub K) :
    bruhatN D K (g * t) = bruhatN D K g * t := by
  obtain ⟨hn, v, hv, v', hv', he⟩ := bruhatN_spec D K hg
  refine bruhatN_eq D K hv ((D.weylSub K).mul_mem hn (D.torusSub_le_weylSub ht))
    ((Subgroup.mem_normalizer_iff.1 (D.torusSub_le_normalizer _ ((D.torusSub K).inv_mem ht)) v').1
      hv') (by (conv_lhs => rw [he]); group)

theorem bruhatN_inv {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) :
    bruhatN D K g⁻¹ = (bruhatN D K g)⁻¹ := by
  obtain ⟨hn, v, hv, v', hv', he⟩ := bruhatN_spec D K hg
  exact bruhatN_eq D K ((D.posSub K).inv_mem hv') ((D.weylSub K).inv_mem hn)
    ((D.posSub K).inv_mem hv) (by (conv_lhs => rw [he]); group)

end Decomposition

/-! ### Moves by a simple Weyl matrix -/

section Moves

variable [Finite J] [P.IsReduced]

theorem sl2Weyl_mul_upper (a : Kˣ) :
    (sl2Weyl : SpecialLinearGroup (Fin 2) K) * sl2Upper (a : K) =
      sl2Upper (-((a⁻¹ : Kˣ) : K)) * sl2Diag (-a⁻¹) * sl2Lower ((a⁻¹ : Kˣ) : K) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, sl2Lower, sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2Upper_mul_weyl (c : Kˣ) :
    sl2Upper (c : K) * (sl2Weyl : SpecialLinearGroup (Fin 2) K) =
      sl2Lower ((c⁻¹ : Kˣ) : K) * sl2Diag (-c) * sl2Upper (-((c⁻¹ : Kˣ) : K)) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, sl2Upper, sl2Lower, sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two]

omit [Finite J] [P.IsReduced] in
/-- `n_α x_α(a) = x_α(-a⁻¹) h_α(-a⁻¹) x_{-α}(a⁻¹)`. -/
theorem wn_mul_x (i : b.support) (a : Kˣ) :
    D.wn i * D.x i (a : K) =
      D.x i (-((a⁻¹ : Kˣ) : K)) * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-a⁻¹)) *
        D.x (P.reflectionPerm i i) ((a⁻¹ : Kˣ) : K) := by
  rw [← ChevalleyData.φ_sl2Upper, ← ChevalleyData.φ_sl2Upper, ← ChevalleyData.φ_sl2Diag,
    ← ChevalleyData.φ_sl2Lower, ChevalleyData.wn, ← map_mul, ← map_mul, ← map_mul,
    sl2Weyl_mul_upper]

omit [Finite J] [P.IsReduced] in
/-- `x_α(c) n_α = x_{-α}(c⁻¹) h_α(-c) x_α(-c⁻¹)`. -/
theorem x_mul_wn (i : b.support) (c : Kˣ) :
    D.x i (c : K) * D.wn i =
      D.x (P.reflectionPerm i i) ((c⁻¹ : Kˣ) : K) *
        D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-c)) *
        D.x i (-((c⁻¹ : Kˣ) : K)) := by
  rw [← ChevalleyData.φ_sl2Upper, ← ChevalleyData.φ_sl2Upper, ← ChevalleyData.φ_sl2Diag,
    ← ChevalleyData.φ_sl2Lower, ChevalleyData.wn, ← map_mul, ← map_mul, ← map_mul,
    sl2Upper_mul_weyl]

omit [Finite J] [P.IsReduced] in
theorem x_mem_chevSub (j : J) (s : K) : D.x j s ∈ D.chevSub K :=
  Subgroup.mem_sup_right (ChevalleyData.rootSub_le_rootsSub (S := Set.univ) trivial
    (ChevalleyData.x_mem_rootSub j s))

omit [Finite J] [P.IsReduced] in
theorem weylSub_le_chevSub' {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) : n ∈ D.chevSub K :=
  D.weylSub_le_chevSub hn

omit [Finite J] in
theorem inv_conj_x_mem_posSub {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) {j : J}
    (hj : b.IsPos ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) j)) (s : K) :
    n⁻¹ * D.x j s * n ∈ D.posSub K := by
  obtain ⟨c, -, h⟩ := weylSub_inv_conj_x D K hn j
  rw [h]
  exact x_mem_posSub D K hj _

omit [Finite J] in
theorem conj_x_mem_posSub {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) {j : J}
    (hj : b.IsPos ((weylPart D K n : Equiv.Perm J) j)) (s : K) :
    n * D.x j s * n⁻¹ ∈ D.posSub K := by
  obtain ⟨c, -, h⟩ := weylSub_conj_x D K hn j
  rw [h]
  exact x_mem_posSub D K hj _

omit [Finite J] [P.IsReduced] in
theorem weylPerm_opp (σ : weylPerms b) (j : J) :
    (σ : Equiv.Perm J) (P.reflectionPerm j j) =
      P.reflectionPerm ((σ : Equiv.Perm J) j) ((σ : Equiv.Perm J) j) :=
  (isWeylLike_of_mem b σ.2).map_reflectionPerm_self j

/-- **Left move, Weyl case.** -/
theorem bruhatN_wn_mul_of_weyl (i : b.support) {n v : GL (Fin D.n) K} (hn : n ∈ D.weylSub K)
    (hv : v ∈ D.posSub K) {a : K}
    (ha : a = 0 ∨ b.IsPos ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) i)) :
    bruhatN D K (D.wn i * (D.x i a * n * v)) = D.wn i * n := by
  have hw := (D.weylSub K).mul_mem (ChevalleyData.wn_mem_weylSub i) hn
  rcases ha with rfl | hpos
  · exact bruhatN_eq D K (D.posSub K).one_mem hw hv (by rw [ChevalleyData.x_zero]; group)
  · exact bruhatN_eq D K (D.posSub K).one_mem hw
      ((D.posSub K).mul_mem (inv_conj_x_mem_posSub D K hn hpos a) hv) (by group)

/-- **Left move, torus case.** -/
theorem bruhatN_wn_mul_of_torus (i : b.support) {n v : GL (Fin D.n) K} (hn : n ∈ D.weylSub K)
    (hv : v ∈ D.posSub K) (a : Kˣ)
    (ha : ¬ b.IsPos ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) i)) :
    bruhatN D K (D.wn i * (D.x i (a : K) * n * v)) =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-a⁻¹)) * n := by
  have hpos : b.IsPos ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J)
      (P.reflectionPerm i i)) := by
    rw [weylPerm_opp, isPos_reflectionPerm_self_iff]
    exact ha
  refine bruhatN_eq D K
    (x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support i.2) (-((a⁻¹ : Kˣ) : K)))
    ((D.weylSub K).mul_mem (D.torusSub_le_weylSub (ChevalleyData.torusHom_mem_torusSub _)) hn)
    ((D.posSub K).mul_mem (inv_conj_x_mem_posSub D K hn hpos ((a⁻¹ : Kˣ) : K)) hv) ?_
  rw [show D.wn i * (D.x i (a : K) * n * v) = D.wn i * D.x i (a : K) * n * v by group,
    wn_mul_x]
  group

/-- **Right move, Weyl case.** -/
theorem bruhatN_mul_wn_of_weyl (i : b.support) {n v : GL (Fin D.n) K} (hn : n ∈ D.weylSub K)
    (hv : v ∈ D.posSub K) {c : K}
    (hc : c = 0 ∨ b.IsPos ((weylPart D K n : Equiv.Perm J) i)) :
    bruhatN D K (v * n * D.x i c * D.wn i) = n * D.wn i := by
  have hw := (D.weylSub K).mul_mem hn (ChevalleyData.wn_mem_weylSub i)
  rcases hc with rfl | hpos
  · exact bruhatN_eq D K hv hw (D.posSub K).one_mem (by rw [ChevalleyData.x_zero]; group)
  · exact bruhatN_eq D K ((D.posSub K).mul_mem hv (conj_x_mem_posSub D K hn hpos c)) hw
      (D.posSub K).one_mem (by group)

/-- **Right move, torus case.** -/
theorem bruhatN_mul_wn_of_torus (i : b.support) {n v : GL (Fin D.n) K} (hn : n ∈ D.weylSub K)
    (hv : v ∈ D.posSub K) (c : Kˣ) (hc : ¬ b.IsPos ((weylPart D K n : Equiv.Perm J) i)) :
    bruhatN D K (v * n * D.x i (c : K) * D.wn i) =
      n * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-c)) := by
  have hpos : b.IsPos ((weylPart D K n : Equiv.Perm J) (P.reflectionPerm i i)) := by
    rw [weylPerm_opp, isPos_reflectionPerm_self_iff]
    exact hc
  refine bruhatN_eq D K ((D.posSub K).mul_mem hv (conj_x_mem_posSub D K hn hpos ((c⁻¹ : Kˣ) : K)))
    ((D.weylSub K).mul_mem hn (D.torusSub_le_weylSub (ChevalleyData.torusHom_mem_torusSub _)))
    (x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support i.2) (-((c⁻¹ : Kˣ) : K))) ?_
  rw [mul_assoc (v * n), x_mul_wn]
  group

theorem wn_inv_conj_mem_posMinusSub (i : b.support) {u : GL (Fin D.n) K}
    (hu : u ∈ D.posMinusSub K i) : (D.wn i)⁻¹ * u * D.wn i ∈ D.posMinusSub K i := by
  have h := D.torus_conj_mem_posMinusSub (i : J)
    (ChevalleyData.torusHom_mem_torusSub (ChevalleyData.corootChar (P := P) (i : J) (-1 : Kˣ)))
    (D.wn_conj_mem_posMinusSub i hu)
  have e := wn_inv_eq D K i
  have : (D.wn i)⁻¹ * u * D.wn i =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-1 : Kˣ)) *
        (D.wn i * u * (D.wn i)⁻¹) *
        (D.torusHom (ChevalleyData.corootChar (P := P) (i : J) (-1 : Kˣ)))⁻¹ := by
    calc (D.wn i)⁻¹ * u * D.wn i = (D.wn i)⁻¹ * u * ((D.wn i)⁻¹)⁻¹ := by rw [inv_inv]
      _ = _ := by conv_lhs => rw [e]
                  group
  rw [this]
  exact h

/-- A factor from `U'_α` on the right of `g` is absorbed by a left move. -/
theorem bruhatN_wn_mul_posMinus (i : b.support) {u g : GL (Fin D.n) K}
    (hu : u ∈ D.posMinusSub K i) (hg : g ∈ D.chevSub K) :
    bruhatN D K (D.wn i * (u * g)) = bruhatN D K (D.wn i * g) := by
  rw [show D.wn i * (u * g) = (D.wn i * u * (D.wn i)⁻¹) * (D.wn i * g) by group]
  exact bruhatN_pos_mul D K (D.posMinusSub_le_posSub i (D.wn_conj_mem_posMinusSub i hu))
    ((D.chevSub K).mul_mem (D.weylSub_le_chevSub (ChevalleyData.wn_mem_weylSub i)) hg)

/-- A factor from `U'_β` on the left of a right move is absorbed. -/
theorem bruhatN_mul_posMinus_wn (i : b.support) {g u : GL (Fin D.n) K}
    (hu : u ∈ D.posMinusSub K i) (hg : g ∈ D.chevSub K) :
    bruhatN D K (g * u * D.wn i) = bruhatN D K (g * D.wn i) := by
  rw [show g * u * D.wn i = (g * D.wn i) * ((D.wn i)⁻¹ * u * D.wn i) by group]
  exact bruhatN_mul_pos D K (D.posMinusSub_le_posSub i (wn_inv_conj_mem_posMinusSub D K i hu))
    ((D.chevSub K).mul_mem hg (D.weylSub_le_chevSub (ChevalleyData.wn_mem_weylSub i)))

/-- **Left moves.** Multiplying on the left by `n_α` either multiplies the `N`-component by
`n_α` or multiplies it by a coroot element `h_α(s)`. -/
theorem bruhatN_wn_mul_cases (i : b.support) {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) :
    bruhatN D K (D.wn i * g) = D.wn i * bruhatN D K g ∨
      ∃ s : Kˣ, bruhatN D K (D.wn i * g) =
        D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) * bruhatN D K g := by
  obtain ⟨hn, u, hu, v, hv, he⟩ := bruhatN_spec D K hg
  generalize bruhatN D K g = n at hn he ⊢
  subst he
  obtain ⟨u', hu', a, rfl⟩ :=
    D.exists_posMinus_mul_x (RootPairing.Base.isPos_of_mem_support i.2) hu
  have hc : D.x i a * n * v ∈ D.chevSub K := (D.chevSub K).mul_mem ((D.chevSub K).mul_mem
    (x_mem_chevSub D K _ _) (D.weylSub_le_chevSub hn)) (posSub_le_chevSub D K hv)
  have key : bruhatN D K (D.wn i * (u' * D.x i a * n * v)) =
      bruhatN D K (D.wn i * (D.x i a * n * v)) := by
    rw [show u' * D.x i a * n * v = u' * (D.x i a * n * v) by group]
    exact bruhatN_wn_mul_posMinus D K i hu' hc
  rw [key]
  by_cases h : a = 0 ∨ b.IsPos ((((weylPart D K n)⁻¹ : weylPerms b) : Equiv.Perm J) i)
  · exact Or.inl (bruhatN_wn_mul_of_weyl D K i hn hv h)
  · push Not at h
    obtain ⟨ha, hneg⟩ := h
    refine Or.inr ⟨-(Units.mk0 a ha)⁻¹, ?_⟩
    simpa using bruhatN_wn_mul_of_torus D K i hn hv (Units.mk0 a ha) hneg

/-- **Right moves.** Multiplying on the right by `n_β` either multiplies the `N`-component by
`n_β` or multiplies it by a coroot element `h_β(s)`. -/
theorem bruhatN_mul_wn_cases (i : b.support) {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) :
    bruhatN D K (g * D.wn i) = bruhatN D K g * D.wn i ∨
      ∃ s : Kˣ, bruhatN D K (g * D.wn i) =
        bruhatN D K g * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) := by
  obtain ⟨hn, u, hu, v, hv, he⟩ := bruhatN_spec D K hg
  generalize bruhatN D K g = n at hn he ⊢
  subst he
  obtain ⟨v', hv', a, hva⟩ :=
    D.exists_posMinus_mul_x (RootPairing.Base.isPos_of_mem_support i.2)
      ((D.posSub K).inv_mem hv)
  have hv_eq : v = D.x i (-a) * v'⁻¹ := by
    rw [ChevalleyData.x_neg, ← _root_.mul_inv_rev, ← hva, inv_inv]
  have hc : u * n * D.x i (-a) ∈ D.chevSub K := (D.chevSub K).mul_mem ((D.chevSub K).mul_mem
    (posSub_le_chevSub D K hu) (D.weylSub_le_chevSub hn)) (x_mem_chevSub D K _ _)
  have key : bruhatN D K (u * n * v * D.wn i) = bruhatN D K (u * n * D.x i (-a) * D.wn i) := by
    rw [hv_eq, ← mul_assoc]
    exact bruhatN_mul_posMinus_wn D K i ((D.posMinusSub K i).inv_mem hv') hc
  rw [key]
  by_cases h : -a = 0 ∨ b.IsPos ((weylPart D K n : Equiv.Perm J) i)
  · exact Or.inl (bruhatN_mul_wn_of_weyl D K i hn hu h)
  · push Not at h
    obtain ⟨ha, hneg⟩ := h
    refine Or.inr ⟨-(Units.mk0 (-a) ha), ?_⟩
    simpa using bruhatN_mul_wn_of_torus D K i hn hu (Units.mk0 (-a) ha) hneg

end Moves

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
