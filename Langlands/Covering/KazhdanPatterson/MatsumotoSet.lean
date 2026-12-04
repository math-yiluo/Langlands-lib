import Langlands.Covering.KazhdanPatterson.MatsumotoDecomp

/-!
# Matsumoto's set and the two commuting actions

`MSet c m` is the set of pairs `(s, w)` of an invertible matrix `s` and a point `w` of the Weyl
set such that `s` lies in the double coset `U · phi w · U` of the upper unipotent group
(Milnor, *Introduction to Algebraic K-Theory*, §12, printed p. 116: the set `X` of pairs with
`ρ(s) = φ(w)`, here over `GL_n`). On it act, on the left,

* `lam k : (s, w) ↦ (diag(k) s, k w)` for `k` in the torus extension,
* `mu t : (s, w) ↦ (t s, w)` for `t` upper unipotent,
* `eta i : (s, w) ↦ (N_i s, Lop i w u)`, `u` the superdiagonal entry at `i` of a left factor,

and, on the right, `lamS k`, `muS t` and `etaS j`. Here `N_i` is the signed simple reflection
`m_α(-1) = m_α(1)⁻¹` in Milnor's notation, used on both sides, whereas Milnor's `η_α` and `η*_β`
multiply by `m_α(1)` on the left and by `m_β(-1)` on the right; `eta` and `etaS` are their
analogues for this representative. Every left operation commutes with every right operation
(`eta_etaS` is the form of Milnor's Lemma 12.10 for these representatives), and
`eta i ∘ eta i = lam h̃_i`, `etaS j ∘ etaS j = lamS h̃_j`, so all operations are permutations.
-/

noncomputable section

open scoped Classical

namespace Langlands.KazhdanPatterson.Matsumoto

open KTheory Equiv TorusExt
open GeneralLinear (monomialRepresentative upperUnipotent transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]

local notation "U" m => upperUnipotent (m + 1) F

variable (c : SteinbergSymbol F A) (m : ℕ)

/-- Matsumoto's set of pairs `(s, w)` with `s ∈ U · phi w · U`. -/
abbrev MSet : Type (max u v) :=
  {x : GeneralLinear (m + 1) F × WSet c m // ∃ t t' : U m, IsDecomp x.1 x.2 t t'}

variable {c m}

namespace MSet

theorem ext' {x y : MSet c m} (h₁ : x.1.1 = y.1.1) (h₂ : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A chosen left unipotent factor. -/
def lt (x : MSet c m) : U m := Classical.choose x.2

/-- A chosen right unipotent factor. -/
def rt (x : MSet c m) : U m := Classical.choose (Classical.choose_spec x.2)

theorem decomp (x : MSet c m) : IsDecomp x.1.1 x.1.2 x.lt x.rt :=
  Classical.choose_spec (Classical.choose_spec x.2)

theorem Lop_lt (i : Fin m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    Lop i x.1.2 (adj x.lt i) = Lop i x.1.2 (adj t i) := by
  by_cases hl : LInv i x.1.2.2
  · rw [adj_left_unique x.decomp h hl]
  · rw [Lop_neg (fun h' => hl h'.1), Lop_neg (fun h' => hl h'.1)]

theorem Rop_rt (j : Fin m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    Rop j x.1.2 (adj x.rt j) = Rop j x.1.2 (adj t' j) := by
  by_cases hr : RInv j x.1.2.2
  · rw [adj_right_unique x.decomp h hr]
  · rw [Rop_neg (fun h' => hr h'.1), Rop_neg (fun h' => hr h'.1)]

/-! ### The operations -/

/-- Left action of the lift of `N_i = m_α(-1)`. -/
def eta (i : Fin m) (x : MSet c m) : MSet c m :=
  ⟨(nmat (simpleSwap i) * x.1.1, Lop i x.1.2 (adj x.lt i)), by
    obtain ⟨t₂, q, h, -, -⟩ := left_decomp i x.decomp
    exact ⟨t₂, q * x.rt, h⟩⟩

/-- Right action of the lift of `N_j = m_β(-1)`. -/
def etaS (j : Fin m) (x : MSet c m) : MSet c m :=
  ⟨(x.1.1 * nmat (simpleSwap j), Rop j x.1.2 (adj x.rt j)), by
    obtain ⟨q, t₂, h, -, -⟩ := right_decomp j x.decomp
    exact ⟨x.lt * q, t₂, h⟩⟩

/-- Left action of the torus extension. -/
def lam (k : TorusExt c (m + 1)) (x : MSet c m) : MSet c m :=
  ⟨(diagonalUnits k.d * x.1.1, lmul k x.1.2), by
    obtain ⟨t₂, h⟩ := diag_left_decomp k x.decomp
    exact ⟨t₂, x.rt, h⟩⟩

/-- Right action of the torus extension. -/
def lamS (k : TorusExt c (m + 1)) (x : MSet c m) : MSet c m :=
  ⟨(x.1.1 * diagonalUnits k.d, rmul k x.1.2), by
    obtain ⟨t₂, h⟩ := diag_right_decomp k x.decomp
    exact ⟨x.lt, t₂, h⟩⟩

/-- Left multiplication by an upper unipotent matrix. -/
def mu (t₀ : U m) (x : MSet c m) : MSet c m :=
  ⟨(t₀.val * x.1.1, x.1.2), ⟨t₀ * x.lt, x.rt, by
    unfold IsDecomp; rw [x.decomp]; simp [mul_assoc]⟩⟩

/-- Right multiplication by an upper unipotent matrix. -/
def muS (t₀ : U m) (x : MSet c m) : MSet c m :=
  ⟨(x.1.1 * t₀.val, x.1.2), ⟨x.lt, x.rt * t₀, by
    unfold IsDecomp; rw [x.decomp]; simp [mul_assoc]⟩⟩

/-! ### Decompositions of the images -/

theorem eta_snd (i : Fin m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    (eta i x).1.2 = Lop i x.1.2 (adj t i) := Lop_lt i x h

theorem eta_decomp (i : Fin m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    ∃ t₂ q : U m, IsDecomp (eta i x).1.1 (eta i x).1.2 t₂ (q * t') ∧
      adj t₂ i = rhoL i x.1.2 (adj t i) ∧ ∀ j, adj q j = deltaL i j x.1.2 (adj t i) := by
  rw [show (eta i x).1.1 = nmat (simpleSwap i) * x.1.1 from rfl, eta_snd i x h]
  exact left_decomp i h

theorem etaS_snd (j : Fin m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    (etaS j x).1.2 = Rop j x.1.2 (adj t' j) := Rop_rt j x h

theorem etaS_decomp (j : Fin m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    ∃ q t₂ : U m, IsDecomp (etaS j x).1.1 (etaS j x).1.2 (t * q) t₂ ∧
      adj t₂ j = rhoR j x.1.2 (adj t' j) ∧ ∀ i, adj q i = deltaR i j x.1.2 (adj t' j) := by
  rw [show (etaS j x).1.1 = x.1.1 * nmat (simpleSwap j) from rfl, etaS_snd j x h]
  exact right_decomp j h

theorem lam_decomp (k : TorusExt c (m + 1)) (x : MSet c m) {t t' : U m}
    (h : IsDecomp x.1.1 x.1.2 t t') : ∃ t₂ : U m, IsDecomp (lam k x).1.1 (lam k x).1.2 t₂ t' :=
  diag_left_decomp k h

theorem lamS_decomp (k : TorusExt c (m + 1)) (x : MSet c m) {t t' : U m}
    (h : IsDecomp x.1.1 x.1.2 t t') : ∃ t₂ : U m, IsDecomp (lamS k x).1.1 (lamS k x).1.2 t t₂ :=
  diag_right_decomp k h

theorem mu_decomp (t₀ : U m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    IsDecomp (mu t₀ x).1.1 (mu t₀ x).1.2 (t₀ * t) t' := by
  change t₀.val * x.1.1 = (t₀ * t).val * phi x.1.2 * t'.val
  rw [h]; simp [mul_assoc]

theorem muS_decomp (t₀ : U m) (x : MSet c m) {t t' : U m} (h : IsDecomp x.1.1 x.1.2 t t') :
    IsDecomp (muS t₀ x).1.1 (muS t₀ x).1.2 t (t' * t₀) := by
  change x.1.1 * t₀.val = t.val * phi x.1.2 * (t' * t₀).val
  rw [h]; simp [mul_assoc]

/-! ### The left and right actions commute -/

/-- **Milnor's Lemma 12.10** for the reflection generators, in the form for the representative
`N_i = m_α(-1)` on both sides. -/
theorem eta_etaS (i j : Fin m) (x : MSet c m) : eta i (etaS j x) = etaS j (eta i x) := by
  obtain ⟨q, t₂, h₁, -, hq⟩ := etaS_decomp j x x.decomp
  obtain ⟨t₃, q', h₂, -, hq'⟩ := eta_decomp i x x.decomp
  apply ext'
  · change nmat (simpleSwap i) * (x.1.1 * nmat (simpleSwap j)) =
      nmat (simpleSwap i) * x.1.1 * nmat (simpleSwap j)
    rw [mul_assoc]
  · rw [eta_snd i _ h₁, etaS_snd j _ h₂, etaS_snd j x x.decomp, eta_snd i x x.decomp, adj_mul,
      adj_mul, hq, hq', add_comm (deltaL i j _ _)]
    exact Lop_Rop _ _ _

theorem eta_lamS (i : Fin m) (k : TorusExt c (m + 1)) (x : MSet c m) :
    eta i (lamS k x) = lamS k (eta i x) := by
  obtain ⟨t₂, h₁⟩ := lamS_decomp k x x.decomp
  apply ext'
  · change nmat (simpleSwap i) * (x.1.1 * diagonalUnits k.d) =
      nmat (simpleSwap i) * x.1.1 * diagonalUnits k.d
    rw [mul_assoc]
  · rw [eta_snd i _ h₁]
    change Lop i (rmul k x.1.2) _ = rmul k (Lop i x.1.2 _)
    rw [Lop_rmul]

theorem eta_muS (i : Fin m) (t₀ : U m) (x : MSet c m) : eta i (muS t₀ x) = muS t₀ (eta i x) := by
  apply ext'
  · change nmat (simpleSwap i) * (x.1.1 * t₀.val) = nmat (simpleSwap i) * x.1.1 * t₀.val
    rw [mul_assoc]
  · rw [eta_snd i _ (muS_decomp t₀ x x.decomp)]
    change _ = (eta i x).1.2
    rw [eta_snd i x x.decomp]
    rfl

theorem lam_etaS (k : TorusExt c (m + 1)) (j : Fin m) (x : MSet c m) :
    lam k (etaS j x) = etaS j (lam k x) := by
  obtain ⟨t₂, h₁⟩ := lam_decomp k x x.decomp
  apply ext'
  · change diagonalUnits k.d * (x.1.1 * nmat (simpleSwap j)) =
      diagonalUnits k.d * x.1.1 * nmat (simpleSwap j)
    rw [mul_assoc]
  · rw [etaS_snd j _ h₁]
    change lmul k (Rop j x.1.2 _) = Rop j (lmul k x.1.2) _
    rw [Rop_lmul]

theorem mu_etaS (t₀ : U m) (j : Fin m) (x : MSet c m) : mu t₀ (etaS j x) = etaS j (mu t₀ x) := by
  apply ext'
  · change t₀.val * (x.1.1 * nmat (simpleSwap j)) = t₀.val * x.1.1 * nmat (simpleSwap j)
    rw [mul_assoc]
  · rw [etaS_snd j _ (mu_decomp t₀ x x.decomp)]
    change (etaS j x).1.2 = _
    rw [etaS_snd j x x.decomp]
    rfl

theorem lam_lamS (k k' : TorusExt c (m + 1)) (x : MSet c m) :
    lam k (lamS k' x) = lamS k' (lam k x) :=
  ext' (mul_assoc _ _ _).symm (lmul_rmul _ _ _)

theorem lam_muS (k : TorusExt c (m + 1)) (t₀ : U m) (x : MSet c m) :
    lam k (muS t₀ x) = muS t₀ (lam k x) := ext' (mul_assoc _ _ _).symm rfl

theorem mu_lamS (t₀ : U m) (k : TorusExt c (m + 1)) (x : MSet c m) :
    mu t₀ (lamS k x) = lamS k (mu t₀ x) := ext' (mul_assoc _ _ _).symm rfl

theorem mu_muS (t₀ t₁ : U m) (x : MSet c m) : mu t₀ (muS t₁ x) = muS t₁ (mu t₀ x) :=
  ext' (mul_assoc _ _ _).symm rfl

/-! ### Squares and inverses -/

theorem nmat_mul_self (i : Fin m) :
    nmat (F := F) (simpleSwap i) * nmat (simpleSwap i) = diagonalUnits (eps i) := by
  rw [nmat, mul_monomialRepresentative, simpleSwap_mul_self, diagonalUnits_eq]
  congr 1
  funext k
  simp only [Pi.mul_apply, colSign_simpleSwap]
  by_cases h₁ : k = i.castSucc
  · subst h₁; simp [simpleSwap_castSucc, eps_castSucc, castSucc_ne_succ]
  · by_cases h₂ : k = i.succ
    · subst h₂; simp [simpleSwap_succ, eps_succ, castSucc_ne_succ]
    · simp [simpleSwap_apply_of_ne i h₁ h₂, h₂, eps_of_ne i h₁ h₂]

theorem eta_eta (i : Fin m) (x : MSet c m) : eta i (eta i x) = lam (htil c i) x := by
  obtain ⟨t₂, q, h₁, hρ, -⟩ := eta_decomp i x x.decomp
  apply ext'
  · change nmat (simpleSwap i) * (nmat (simpleSwap i) * x.1.1) = diagonalUnits (eps i) * x.1.1
    rw [← mul_assoc, nmat_mul_self]
  · rw [eta_snd i _ h₁, hρ, eta_snd i x x.decomp, Lop_Lop]
    rfl

theorem etaS_etaS (j : Fin m) (x : MSet c m) : etaS j (etaS j x) = lamS (htil c j) x := by
  obtain ⟨q, t₂, h₁, hρ, -⟩ := etaS_decomp j x x.decomp
  apply ext'
  · change x.1.1 * nmat (simpleSwap j) * nmat (simpleSwap j) = x.1.1 * diagonalUnits (eps j)
    rw [mul_assoc, nmat_mul_self]
  · rw [etaS_snd j _ h₁, hρ, etaS_snd j x x.decomp, Rop_Rop]
    rfl

theorem lam_lam (k k' : TorusExt c (m + 1)) (x : MSet c m) :
    lam k (lam k' x) = lam (k * k') x :=
  ext' (by
    change diagonalUnits k.d * (diagonalUnits k'.d * x.1.1) = diagonalUnits (k * k').d * x.1.1
    rw [TorusExt.mul_d, map_mul, mul_assoc]) (lmul_lmul _ _ _)

theorem lam_one (x : MSet c m) : lam 1 x = x :=
  ext' (by change diagonalUnits (1 : TorusExt c (m + 1)).d * x.1.1 = x.1.1; simp) (lmul_one _)

theorem lamS_lamS (k k' : TorusExt c (m + 1)) (x : MSet c m) :
    lamS k (lamS k' x) = lamS (k' * k) x :=
  ext' (by
    change x.1.1 * diagonalUnits k'.d * diagonalUnits k.d = x.1.1 * diagonalUnits (k' * k).d
    rw [TorusExt.mul_d, map_mul, mul_assoc]) (rmul_rmul _ _ _)

theorem lamS_one (x : MSet c m) : lamS 1 x = x :=
  ext' (by change x.1.1 * diagonalUnits (1 : TorusExt c (m + 1)).d = x.1.1; simp) (rmul_one _)

theorem mu_mu (t₀ t₁ : U m) (x : MSet c m) : mu t₀ (mu t₁ x) = mu (t₀ * t₁) x :=
  ext' (by
    change t₀.val * (t₁.val * x.1.1) = (t₀ * t₁).val * x.1.1
    simp [mul_assoc]) rfl

theorem mu_one (x : MSet c m) : mu 1 x = x :=
  ext' (by change (1 : U m).val * x.1.1 = x.1.1; simp) rfl

theorem muS_muS (t₀ t₁ : U m) (x : MSet c m) : muS t₀ (muS t₁ x) = muS (t₁ * t₀) x :=
  ext' (by
    change x.1.1 * t₁.val * t₀.val = x.1.1 * (t₁ * t₀).val
    simp [mul_assoc]) rfl

theorem muS_one (x : MSet c m) : muS 1 x = x :=
  ext' (by change x.1.1 * (1 : U m).val = x.1.1; simp) rfl

end MSet

end Langlands.KazhdanPatterson.Matsumoto
