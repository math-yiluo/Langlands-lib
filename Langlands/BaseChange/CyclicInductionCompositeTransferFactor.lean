import Langlands.BaseChange.CyclicInductionCompositeCoordinates
import Langlands.BaseChange.CyclicInductionLeviTransferFactor
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.KappaOrbitalDescent

/-! # The cyclic induction factor over a product of copies of a field -/

noncomputable section

open scoped BigOperators

namespace Langlands.BaseChange

open Module Langlands.JacquetLanglands
open Langlands.GeneralLinear (BlockShape)

universe u v w

section Combinatorics

/-- An ordered pair product over a lexicographically ordered index splits into the pairs with
distinct first coordinates and the pairs with equal first coordinates. -/
theorem orderedPairProduct_lex {n q N : ℕ} {M : Type*} [CommMonoid M]
    (R : Fin N → Fin N → M) (e : Fin q × Fin n ≃ Fin N)
    (he : ∀ x y, e x < e y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) :
    orderedPairProduct R =
      (∏ u : Fin q, ∏ u' ∈ Finset.Ioi u, ∏ a : Fin n, ∏ b : Fin n, R (e (u, a)) (e (u', b))) *
        ∏ u : Fin q, ∏ a : Fin n, ∏ b ∈ Finset.Ioi a, R (e (u, a)) (e (u, b)) := by
  classical
  have hIoi : ∀ {k : ℕ} (f : Fin k → M) (i : Fin k),
      ∏ j ∈ Finset.Ioi i, f j = ∏ j, if i < j then f j else 1 := by
    intro k f i
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp [Finset.mem_Ioi]
  unfold orderedPairProduct
  simp_rw [hIoi]
  rw [← e.prod_comp]
  simp_rw [← e.prod_comp (fun j => if _ < j then _ else _)]
  have hsplit : ∀ x y : Fin q × Fin n,
      (if e x < e y then R (e x) (e y) else 1) =
        (if x.1 < y.1 then R (e x) (e y) else 1) *
          (if x.1 = y.1 ∧ x.2 < y.2 then R (e x) (e y) else 1) := by
    intro x y
    by_cases h₁ : x.1 < y.1
    · have h₂ : ¬ (x.1 = y.1 ∧ x.2 < y.2) := fun h => (lt_irrefl _) (h.1 ▸ h₁)
      rw [ite_eq_left ((he x y).2 (Or.inl h₁)), ite_eq_left h₁, ite_eq_right h₂, mul_one]
    · by_cases h₂ : x.1 = y.1 ∧ x.2 < y.2
      · rw [ite_eq_left ((he x y).2 (Or.inr h₂)), ite_eq_right h₁, ite_eq_left h₂, one_mul]
      · have h : ¬ e x < e y := fun h => ((he x y).1 h).elim h₁ h₂
        rw [ite_eq_right h, ite_eq_right h₁, ite_eq_right h₂, one_mul]
  simp_rw [hsplit, Finset.prod_mul_distrib, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u' _ => ?_
    by_cases h : u < u'
    · simp [h]
    · simp [h]
  · refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.prod_eq_single u]
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp
    · intro u' _ hu'
      exact Finset.prod_eq_one fun b _ => by simp [Ne.symm hu']
    · intro h
      exact absurd (Finset.mem_univ u) h

/-- The lexicographic enumeration `(u, a) ↦ n u + a` of `Fin q × Fin n`. -/
def lexIndexEquiv (n q : ℕ) : Fin q × Fin n ≃ Fin (n * q) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm q n))

@[simp]
theorem lexIndexEquiv_val (n q : ℕ) (x : Fin q × Fin n) :
    (lexIndexEquiv n q x : ℕ) = x.2 + n * x.1 := rfl

theorem lexIndexEquiv_lt_iff (n q : ℕ) (x y : Fin q × Fin n) :
    lexIndexEquiv n q x < lexIndexEquiv n q y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  rw [Fin.lt_def, lexIndexEquiv_val, lexIndexEquiv_val, Fin.lt_def,
    Fin.lt_def, ← Fin.val_eq_val]
  obtain ⟨⟨u, hu⟩, ⟨a, ha⟩⟩ := x
  obtain ⟨⟨u', hu'⟩, ⟨b, hb⟩⟩ := y
  simp only
  constructor
  · intro h
    rcases lt_trichotomy u u' with h' | h' | h'
    · exact Or.inl h'
    · subst h'
      exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : n * u' + n ≤ n * u := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left n h'
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : n * u + n ≤ n * u' := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left n h
      omega
    · omega

theorem lexIndexEquiv_div (n q : ℕ) (x : Fin q × Fin n) :
    (lexIndexEquiv n q x : ℕ) / n = x.1 := by
  rw [lexIndexEquiv_val, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero fun h => by
    subst h; exact x.2.elim0), Nat.div_eq_of_lt x.2.isLt, zero_add]

theorem lexIndexEquiv_mod (n q : ℕ) (x : Fin q × Fin n) :
    (lexIndexEquiv n q x : ℕ) % n = x.2 := by
  rw [lexIndexEquiv_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]

end Combinatorics

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
  {E' : Type w} [Field E'] [Algebra F E'] {m p q : ℕ}

section Coordinates

variable {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'} (c : E ≃ₐ[F] (Fin (p + 1) → E'))

/-- In cyclic product coordinates, `σ^i` moves the coordinates by `i` places and applies a
power of `τ` for each wrap. -/
theorem compositeCoordinates_pow
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) (i : ℕ) (x : E) (j : Fin (p + 1)) :
    c ((σ ^ i) x) j = (τ ^ ((j + i) / (p + 1)))
      (c x ⟨(j + i) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩) := by
  induction i generalizing x with
  | zero =>
    have h0 : ((j : ℕ) + 0) / (p + 1) = 0 := Nat.div_eq_of_lt j.isLt
    have h1 : ((j : ℕ) + 0) % (p + 1) = j := Nat.mod_eq_of_lt j.isLt
    have hfin : (⟨((j : ℕ) + 0) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ : Fin (p + 1)) = j :=
      Fin.ext h1
    rw [hfin, h0, pow_zero, AlgEquiv.one_apply, pow_zero, AlgEquiv.one_apply]
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih (σ x)]
    have hn : 0 < p + 1 := Nat.succ_pos p
    set Q := ((j : ℕ) + i) / (p + 1) with hQ
    set k := ((j : ℕ) + i) % (p + 1) with hk
    have hkn : k < p + 1 := Nat.mod_lt _ hn
    have hdec : (p + 1) * Q + k = (j : ℕ) + i := Nat.div_add_mod _ _
    by_cases hkp : k < p
    · have h₁ : (j : ℕ) + (i + 1) = (p + 1) * Q + (k + 1) := by omega
      have hdiv : ((j : ℕ) + (i + 1)) / (p + 1) = Q := by
        rw [h₁, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : ((j : ℕ) + (i + 1)) % (p + 1) = k + 1 := by
        rw [h₁, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hs := hshift x ⟨k, hkp⟩
      have hc : (Fin.castSucc ⟨k, hkp⟩ : Fin (p + 1)) = ⟨k, hkn⟩ := rfl
      rw [hc] at hs
      have hfin : (⟨((j : ℕ) + (i + 1)) % (p + 1), Nat.mod_lt _ hn⟩ : Fin (p + 1)) =
          Fin.succ ⟨k, hkp⟩ := Fin.ext hmod
      rw [hs, hfin, hdiv]
    · have hkp' : k = p := by omega
      have h₁ : (j : ℕ) + (i + 1) = (p + 1) * (Q + 1) + 0 := by
        rw [Nat.mul_succ]; omega
      have hdiv : ((j : ℕ) + (i + 1)) / (p + 1) = Q + 1 := by
        rw [h₁, Nat.mul_add_div hn, Nat.zero_div, Nat.add_zero]
      have hmod : ((j : ℕ) + (i + 1)) % (p + 1) = 0 := by
        rw [h₁, Nat.mul_add_mod, Nat.zero_mod]
      have hc : (⟨k, hkn⟩ : Fin (p + 1)) = Fin.last p := Fin.ext hkp'
      have hfin : (⟨((j : ℕ) + (i + 1)) % (p + 1), Nat.mod_lt _ hn⟩ : Fin (p + 1)) = 0 :=
        Fin.ext hmod
      rw [hc, hwrap, hfin, hdiv, pow_succ, AlgEquiv.mul_apply]

end Coordinates

section Discriminant

private theorem weylDiscriminant_reindex_finCongr {K : Type*} [Field K] {n l : ℕ}
    (h : n = l) (g : GeneralLinear n K) :
    weylDiscriminant (GeneralLinear.reindex (R := K) (finCongr h) g) = weylDiscriminant g := by
  subst l
  have hg : GeneralLinear.reindex (R := K) (finCongr (rfl : n = n)) g = g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hg]

private theorem isRegularSemisimple_reindex_finCongr {K : Type*} [Field K] {n l : ℕ}
    (h : n = l) (g : GeneralLinear n K) :
    IsRegularSemisimple (GeneralLinear.reindex (R := K) (finCongr h) g) ↔
      IsRegularSemisimple g := by
  subst l
  have hg : GeneralLinear.reindex (R := K) (finCongr (rfl : n = n)) g = g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hg]

variable (hm : 0 < m)

local notation "B" => cyclicInductionSplitBlockShape m (p + 1) hm

theorem norm_weylDiscriminantRing_composite [Module.Finite F E']
    (c : E ≃ₐ[F] (Fin (p + 1) → E')) (γ : GeneralLinear m E) :
    Algebra.norm F (AuxiliaryTransfer.weylDiscriminantRing γ) =
      ∏ k, Algebra.norm F (weylDiscriminant (compositeBlockEquiv hm c γ k)) := by
  rw [← Algebra.norm_eq_of_algEquiv c,
    Langlands.Global.AdelicFunctoriality.norm_pi F (Fin (p + 1)) (fun _ => E')]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [AuxiliaryTransfer.weylDiscriminant_eq_ring]
  congr 1
  exact AuxiliaryTransfer.map_weylDiscriminantRing
    ((Pi.evalRingHom (fun _ : Fin (p + 1) => E') k).comp c.toRingHom) γ

/-- Regularity of the restriction descends to the block diagonal element of the field
blocks. -/
theorem isRegularSemisimple_compositeLevi {τ : E' ≃ₐ[F] E'} (hτ : IsCyclicAlgebra τ q)
    (c : E ≃ₐ[F] (Fin (p + 1) → E')) {d : ℕ} (b : Basis (Fin d) F E)
    (b' : Basis (Fin q) F E') (h : m * (p + 1) * q = m * d) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (algebraRestrictionEmbedding b m γ)) :
    IsRegularSemisimple (algebraRestrictionEmbedding b' (m * (p + 1))
        ((B).leviEmbedding E' (compositeBlockEquiv hm c γ))) ∧
      IsRegularSemisimple ((B).leviEmbedding E' (compositeBlockEquiv hm c γ)) := by
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_composite hm c b b' h
  have h₁ : IsRegularSemisimple (GeneralLinear.reindex (finCongr h)
      (algebraRestrictionEmbedding b' (m * (p + 1))
        ((B).leviEmbedding E' (compositeBlockEquiv hm c γ)))) := by
    have h₂ := isRegularSemisimple_conj hγ x
    rwa [hx γ, show ∀ y : GeneralLinear (m * d) F, x⁻¹ * (x * y * x⁻¹) * x = y from
      fun y => by group] at h₂
  have hreg := (isRegularSemisimple_reindex_finCongr h _).1 h₁
  exact ⟨hreg, isRegularSemisimple_of_restrictionEmbedding hτ b' hreg⟩

/-- The positive discriminant ratio over the product algebra is the ratio for the block
diagonal element over the field, times the square root of the absolute norm of the relative
parabolic discriminant. -/
theorem algebraInductionDiscriminantRatio_composite [Module.Finite F E']
    {τ : E' ≃ₐ[F] E'} (hτ : IsCyclicAlgebra τ q) (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (aF : F →* ℝ) (ha : ∀ t : F, 0 ≤ aF t) {d : ℕ} (b : Basis (Fin d) F E)
    (b' : Basis (Fin q) F E') (h : m * (p + 1) * q = m * d) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (algebraRestrictionEmbedding b m γ)) :
    algebraInductionDiscriminantRatio aF b γ =
      algebraInductionDiscriminantRatio aF b' ((B).leviEmbedding E' (compositeBlockEquiv hm c γ)) *
        Real.sqrt (aF (Algebra.norm F
          (relativeParabolicDiscriminant (B) E' (compositeBlockEquiv hm c γ)))) := by
  classical
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_composite hm c b b' h
  set z := compositeBlockEquiv hm c γ with hz
  obtain ⟨_, hγ'⟩ := isRegularSemisimple_compositeLevi hm hτ c b b' h γ hγ
  have hblock (k : Fin (p + 1)) : IsRegularSemisimple (z k) := isRegularSemisimple_block (B) hγ' k
  have hrel : relativeParabolicDiscriminant (B) E' z ≠ 0 := relativeParabolicDiscriminant_ne_zero (B) hγ'
  have hD : weylDiscriminant (algebraRestrictionEmbedding b m γ) =
      weylDiscriminant (algebraRestrictionEmbedding b' (m * (p + 1)) ((B).leviEmbedding E' z)) := by
    rw [hx γ, weylDiscriminant_conj, weylDiscriminant_reindex_finCongr]
  have hN := norm_weylDiscriminantRing_composite hm c γ
  rw [← hz] at hN
  have hN' : Algebra.norm F (AuxiliaryTransfer.weylDiscriminantRing ((B).leviEmbedding E' z)) =
      (∏ k, Algebra.norm F (weylDiscriminant (z k))) *
        Algebra.norm F (relativeParabolicDiscriminant (B) E' z) := by
    rw [← AuxiliaryTransfer.weylDiscriminant_eq_ring, weylDiscriminant_leviEmbedding _ _ hblock,
      map_mul, map_prod]
  have hpos : ∀ t : F, t ≠ 0 → 0 < aF t := fun t ht =>
    lt_of_le_of_ne (ha t) ((isUnit_iff_ne_zero.mpr ht).map aF).ne_zero.symm
  have hP : ∏ k, Algebra.norm F (weylDiscriminant (z k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    refine Algebra.norm_ne_zero_iff.mpr ?_
    obtain ⟨hu, heq⟩ := det_ordinaryWeylDifferential _ (hblock k)
    exact heq ▸ hu.ne_zero
  have hR : Algebra.norm F (relativeParabolicDiscriminant (B) E' z) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hrel
  have hsP : Real.sqrt (aF (∏ k, Algebra.norm F (weylDiscriminant (z k)))) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos _ hP)).ne'
  have hsR : Real.sqrt (aF (Algebra.norm F (relativeParabolicDiscriminant (B) E' z))) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos _ hR)).ne'
  unfold algebraInductionDiscriminantRatio
  rw [hD, hN, hN', map_mul, Real.sqrt_mul (ha _)]
  field_simp

end Discriminant

section Phase

open Classical in
/-- The unit phase is unchanged when its argument over `E` is the scalar `t` and its argument
over `E'` times the scalar `N` is `t`, provided `N` is nonzero with trivial character value. -/
private theorem unitPhase_eq_of_mul_scalar [Nontrivial E] (κ : Fˣ →* Circle) {w : E} {w' : E'}
    {t N : F} (hN : N ≠ 0) (hκN : κ (Units.mk0 N hN) = 1) (hw : w = algebraMap F E t)
    (hw' : w' * algebraMap F E' N = algebraMap F E' t) :
    (if h : ∃ a : Fˣ, algebraMap F E (a : F) = w then (κ h.choose : ℂ) else 0) =
      if h : ∃ a : Fˣ, algebraMap F E' (a : F) = w' then (κ h.choose : ℂ) else 0 := by
  have hNE : algebraMap F E' N ≠ 0 := (map_ne_zero (algebraMap F E')).mpr hN
  by_cases ht : t = 0
  · have hw0 : w = 0 := by rw [hw, ht, map_zero]
    have hw'0 : w' = 0 := by
      rw [ht, map_zero] at hw'
      exact (mul_eq_zero.mp hw').resolve_right hNE
    have hn₁ : ¬ ∃ a : Fˣ, algebraMap F E (a : F) = w := by
      rintro ⟨a, ha⟩
      rw [hw0] at ha
      exact a.ne_zero ((map_eq_zero (algebraMap F E)).mp ha)
    have hn₂ : ¬ ∃ a : Fˣ, algebraMap F E' (a : F) = w' := by
      rintro ⟨a, ha⟩
      rw [hw'0] at ha
      exact a.ne_zero ((map_eq_zero (algebraMap F E')).mp ha)
    rw [dite_eq_right hn₁, dite_eq_right hn₂]
  · have hw'' : w' = algebraMap F E' (t * N⁻¹) := by
      rw [map_mul, map_inv₀, ← hw', mul_inv_cancel_right₀ hNE]
    have hval : ((Units.mk0 t ht * (Units.mk0 N hN)⁻¹ : Fˣ) : F) = t * N⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0]
    have h₁ : ∃ a : Fˣ, algebraMap F E (a : F) = w := ⟨Units.mk0 t ht, hw.symm⟩
    have h₂ : ∃ a : Fˣ, algebraMap F E' (a : F) = w' :=
      ⟨Units.mk0 t ht * (Units.mk0 N hN)⁻¹, by rw [hval, hw'']⟩
    have hc₁ : h₁.choose = Units.mk0 t ht :=
      Units.ext ((algebraMap F E).injective (h₁.choose_spec.trans hw))
    have hc₂ : h₂.choose = Units.mk0 t ht * (Units.mk0 N hN)⁻¹ :=
      Units.ext ((algebraMap F E').injective (h₂.choose_spec.trans (by rw [hval, hw''])))
    rw [dite_eq_left h₁, dite_eq_left h₂, hc₁, hc₂, map_mul, map_inv, hκN, inv_one, mul_one]

variable (hm : 0 < m)

local notation "B" => cyclicInductionSplitBlockShape m (p + 1) hm

/-- The first coordinate of the resultant product over the product algebra is the ordered
pair product of the resultants of the conjugated field blocks: the position `i` corresponds to
the block `i mod (p + 1)` conjugated by `τ ^ (i / (p + 1))`. -/
theorem compositeResultantProduct_eval_zero {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'}
    (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) (γ : GeneralLinear m E) :
    c (cyclicAlgebraResultantProduct σ ((p + 1) * q) γ) 0 =
      orderedPairProduct (fun i j : Fin ((p + 1) * q) =>
        LeviTransferFactor.blockResultant (B) τ (compositeBlockEquiv hm c γ)
          ⟨i % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ ⟨j % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩
          (i / (p + 1)) (j / (p + 1))) := by
  let ev : E →+* E' := (Pi.evalRingHom (fun _ : Fin (p + 1) => E') 0).comp c.toRingHom
  have hCoeff (i : ℕ) :
      (entrywiseAut (σ ^ i) m γ).val.map ev =
        (compositeBlockEquiv hm c γ ⟨i % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩).val.map
          (τ ^ (i / (p + 1))).toRingHom := by
    ext a b
    have h := compositeCoordinates_pow c hshift hwrap i (γ a b) 0
    simp only [Fin.val_zero, zero_add] at h
    exact h
  change ev (cyclicAlgebraResultantProduct σ ((p + 1) * q) γ) = _
  simp only [cyclicAlgebraResultantProduct, orderedPairProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  change ev (Polynomial.resultant (entrywiseAut (σ ^ (i : ℕ)) m γ).val.charpoly
    (entrywiseAut (σ ^ (j : ℕ)) m γ).val.charpoly m m) = _
  rw [← Polynomial.resultant_map_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map,
    hCoeff, hCoeff, Matrix.charpoly_map, Matrix.charpoly_map]
  unfold LeviTransferFactor.blockResultant
  rw [LeviTransferFactor.natDegree_conjCharpoly, LeviTransferFactor.natDegree_conjCharpoly]
  rfl

/-- The ordered pair product of the conjugated block resultants, in the lexicographic order of
`(power of τ, block)`, is the resultant product of the block diagonal element over `E'` times
the norms of the resultants of distinct blocks. -/
theorem orderedPairProduct_compositeBlockResultant [Module.Finite F E'] {τ : E' ≃ₐ[F] E'}
    (hτ : IsCyclicAlgebra τ q) (z : (B).Levi E') :
    orderedPairProduct (fun i j : Fin ((p + 1) * q) =>
        LeviTransferFactor.blockResultant (B) τ z
          ⟨i % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ ⟨j % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩
          (i / (p + 1)) (j / (p + 1))) =
      cyclicAlgebraResultantProduct τ q ((B).leviEmbedding E' z) *
        algebraMap F E' (∏ s : Fin (p + 1), ∏ t ∈ Finset.Ioi s,
          Algebra.norm F (Polynomial.resultant (z s).val.charpoly (z t).val.charpoly)) := by
  have hfin (x : Fin q × Fin (p + 1)) :
      (⟨(lexIndexEquiv (p + 1) q x : ℕ) % (p + 1), Nat.mod_lt _ (Nat.succ_pos p)⟩ :
        Fin (p + 1)) = x.2 :=
    Fin.ext (lexIndexEquiv_mod _ _ x)
  rw [orderedPairProduct_lex _ (lexIndexEquiv (p + 1) q) (lexIndexEquiv_lt_iff _ _)]
  simp only [hfin, lexIndexEquiv_div]
  rw [cyclicAlgebraResultantProduct_eq_cyclicResultantProduct,
    LeviTransferFactor.cyclicResultantProduct_leviEmbedding, map_prod]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.prod_comm, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact LeviTransferFactor.prod_blockResultant_diag (B) τ z hτ s t

/-- Over a product of `p + 1` copies of a field `E'`, the cyclic induction factor of `γ` is the
factor over `E'` of the block diagonal element of the coordinates of `γ`, for the first
coordinate of `e₀`, times the square root of the absolute norm of the relative parabolic
discriminant. The character is assumed trivial on the norms from `E'`. -/
theorem algebraInductionTransferFactor_composite [Module.Finite F E']
    {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'} (hσ : IsCyclicAlgebra σ ((p + 1) * q))
    (hτ : IsCyclicAlgebra τ q) (c : E ≃ₐ[F] (Fin (p + 1) → E'))
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0))
    (aF : F →* ℝ) (ha : ∀ t : F, 0 ≤ aF t) (b : Basis (Fin ((p + 1) * q)) F E)
    (b' : Basis (Fin q) F E') (κ : Fˣ →* Circle)
    (hκ : ∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1)
    (e₀ : E) (hEig : σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (algebraRestrictionEmbedding b m γ)) :
    algebraInductionTransferFactor aF b κ σ e₀ γ =
      algebraInductionTransferFactor aF b' κ τ (c e₀ 0)
          ((B).leviEmbedding E' (compositeBlockEquiv hm c γ)) *
        (Real.sqrt (aF (Algebra.norm F
          (relativeParabolicDiscriminant (B) E' (compositeBlockEquiv hm c γ)))) : ℂ) := by
  classical
  have : Nontrivial E := c.toEquiv.nontrivial
  have h : m * (p + 1) * q = m * ((p + 1) * q) := Nat.mul_assoc _ _ _
  obtain ⟨_, hγ'⟩ := isRegularSemisimple_compositeLevi hm hτ c b b' h γ hγ
  have hCop := pairwise_isCoprime_charpoly_of_isRegularSemisimple (B)
    (compositeBlockEquiv hm c γ) hγ'
  obtain ⟨R, hR⟩ : ∃ R : E', R = ∏ s : Fin (p + 1), ∏ t ∈ Finset.Ioi s,
      Polynomial.resultant (compositeBlockEquiv hm c γ s).val.charpoly
        (compositeBlockEquiv hm c γ t).val.charpoly := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : F, N = ∏ s : Fin (p + 1), ∏ t ∈ Finset.Ioi s,
      Algebra.norm F (Polynomial.resultant (compositeBlockEquiv hm c γ s).val.charpoly
        (compositeBlockEquiv hm c γ t).val.charpoly) := ⟨_, rfl⟩
  have hNR : Algebra.norm F R = N := by
    rw [hR, hN, map_prod]
    exact Finset.prod_congr rfl fun s _ => map_prod _ _ _
  have hR0 : R ≠ 0 := by
    rw [hR]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => Finset.prod_ne_zero_iff.mpr fun t ht =>
      Polynomial.resultant_ne_zero _ _ (hCop (Finset.mem_Ioi.mp ht).ne)
  have hN0 : N ≠ 0 := hNR ▸ Algebra.norm_ne_zero_iff.mpr hR0
  have hκN : κ (Units.mk0 N hN0) = 1 := hκ _ ⟨R, hNR⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = e₀ * cyclicAlgebraResultantProduct σ ((p + 1) * q) γ :=
    ⟨_, rfl⟩
  have hfixed : σ w = w := by
    have hs : ((-1 : E) ^ (m * ((p + 1) * q - 1))) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    rw [hw, map_mul, hEig, cyclicAlgebraResultantProduct_map_generator hσ γ]
    calc
      _ = ((-1 : E) ^ (m * ((p + 1) * q - 1))) ^ 2 *
          (e₀ * cyclicAlgebraResultantProduct σ ((p + 1) * q) γ) := by ring
      _ = _ := by rw [hs, one_mul]
  obtain ⟨t, ht⟩ := hσ.2.2.2.2 w hfixed
  have hw' : c e₀ 0 * cyclicAlgebraResultantProduct τ q
      ((B).leviEmbedding E' (compositeBlockEquiv hm c γ)) * algebraMap F E' N =
        algebraMap F E' t := by
    have h₁ : c w 0 = algebraMap F E' t := by
      rw [← ht, AlgEquiv.commutes, Pi.algebraMap_apply]
    rw [← h₁, hw, map_mul, Pi.mul_apply, compositeResultantProduct_eval_zero hm c hshift hwrap γ,
      orderedPairProduct_compositeBlockResultant hm hτ, mul_assoc, hN]
  have hphase := unitPhase_eq_of_mul_scalar κ hN0 hκN ht.symm hw'
  rw [algebraInductionTransferFactor, algebraInductionTransferFactor,
    algebraInductionDiscriminantRatio_composite hm hτ c aF ha b b' h γ hγ, ← hw]
  change _ * (if h : ∃ a : Fˣ, algebraMap F E (a : F) = w then (κ h.choose : ℂ) else 0) =
    _ * (if h : ∃ a : Fˣ, algebraMap F E' (a : F) = c e₀ 0 * cyclicAlgebraResultantProduct τ q
      ((B).leviEmbedding E' (compositeBlockEquiv hm c γ)) then (κ h.choose : ℂ) else 0) * _
  rw [hphase]
  push_cast
  ring

end Phase

/-- Over a product of `p + 1` copies of a cyclic field extension `E'/F` of degree `q`, whose
generator shifts the coordinates and wraps by the generator of `E'`, the cyclic induction factor
of a regular element is the factor over `E'` of the block diagonal element of its coordinates,
for the first coordinate of `e₀`, times the square root of the absolute norm of the relative
parabolic discriminant. The character is assumed trivial on the norms from `E'`. -/
def CyclicInductionCompositeTransferFactorStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [CommRing E] [Algebra F E] (E' : Type w) [Field E']
    [Algebra F E'] [Module.Finite F E'] (m p q : ℕ) (hm : 0 < m) (σ : E ≃ₐ[F] E)
    (τ : E' ≃ₐ[F] E'), IsCyclicAlgebra σ ((p + 1) * q) → IsCyclicAlgebra τ q →
    ∀ c : E ≃ₐ[F] (Fin (p + 1) → E'),
    (∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ) →
    (∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) →
    ∀ (aF : F →* ℝ), (∀ t : F, 0 ≤ aF t) →
    ∀ (b : Basis (Fin ((p + 1) * q)) F E) (b' : Basis (Fin q) F E') (κ : Fˣ →* Circle),
    (∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1) →
    ∀ e₀ : E, σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀ →
    ∀ γ : GeneralLinear m E, IsRegularSemisimple (algebraRestrictionEmbedding b m γ) →
      algebraInductionTransferFactor aF b κ σ e₀ γ =
        algebraInductionTransferFactor aF b' κ τ (c e₀ 0)
            ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E'
              (compositeBlockEquiv hm c γ)) *
          (Real.sqrt (aF (Algebra.norm F (relativeParabolicDiscriminant
            (cyclicInductionSplitBlockShape m (p + 1) hm) E' (compositeBlockEquiv hm c γ)))) : ℂ)

theorem cyclicInductionCompositeTransferFactor :
    CyclicInductionCompositeTransferFactorStatement.{u, v, w} := by
  intro F _ E _ _ E' _ _ _ m p q hm σ τ hσ hτ c hshift hwrap aF ha b b' κ hκ e₀ hEig γ hγ
  exact algebraInductionTransferFactor_composite hm hσ hτ c hshift hwrap aF ha b b' κ hκ e₀ hEig
    γ hγ

end Langlands.BaseChange
