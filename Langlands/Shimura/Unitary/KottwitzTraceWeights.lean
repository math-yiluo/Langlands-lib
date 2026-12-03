import Langlands.Shimura.Unitary.KottwitzHarrisComparison
import Langlands.Shimura.Unitary.KottwitzFramePolynomial
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Fin

/-! # The standard exterior basis under the pinned CM crossing -/

noncomputable section

set_option autoImplicit false

open Module exteriorPower Set.powersetCard
open scoped Classical Matrix Finset

namespace Langlands.Shimura.KottwitzDual

universe u v

/-- The basis index obtained by complementing a subset and reversing the
ambient order. -/
def crossingIndex {n k m : ℕ} (h : k + m = n) (U : Set.powersetCard (Fin n) k) :
    Set.powersetCard (Fin n) m :=
  ⟨U.1ᶜ.map Fin.revPerm.toEmbedding, by
    change (U.1ᶜ.map Fin.revPerm.toEmbedding).card = m
    rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, U.2]
    omega⟩

@[simp] theorem mem_crossingIndex {n k m : ℕ} (h : k + m = n)
    (U : Set.powersetCard (Fin n) k) (i : Fin n) :
    i ∈ (crossingIndex h U).1 ↔ Fin.rev i ∉ U.1 := by
  change i ∈ U.1ᶜ.map Fin.revPerm.toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply, Finset.mem_compl]

private theorem sign_append_rev {k m : ℕ} {f : Fin k → Fin (k + m)}
    {g : Fin m → Fin (k + m)} (hf : StrictMono f) (hg : StrictMono g)
    (σ : Equiv.Perm (Fin (k + m)))
    (hl : ∀ i, σ (Fin.castAdd m i) = f i)
    (hr : ∀ j, σ (Fin.natAdd k j) = Fin.rev (g j)) :
    σ.sign = ∏ j : Fin m, (-1 : ℤˣ) ^ (g j : ℕ) := by
  rw [σ.sign_eq_prod_prod_Iio, ← Equiv.prod_comp finSumFinEquiv
    (fun j => ∏ i ∈ Finset.Iio j, (if σ i < σ j then 1 else -1 : ℤˣ)), Fintype.prod_sum_type]
  have hleft (j : Fin k) : ∏ i ∈ Finset.Iio (Fin.castAdd m j),
      (if σ i < σ (Fin.castAdd m j) then 1 else -1 : ℤˣ) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [Finset.mem_Iio] at hi
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · rw [finSumFinEquiv_apply_left, hl, hl, ite_eq_left (hf (show i < j from hi))]
    · rw [finSumFinEquiv_apply_right] at hi
      have := Fin.lt_def.mp hi
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  change ((∏ j : Fin k, ∏ i ∈ Finset.Iio (Fin.castAdd m j),
      (if σ i < σ (Fin.castAdd m j) then 1 else -1 : ℤˣ)) *
    (∏ j : Fin m, ∏ i ∈ Finset.Iio (Fin.natAdd k j),
      (if σ i < σ (Fin.natAdd k j) then 1 else -1 : ℤˣ))) = _
  simp only [hleft, Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  let t := Fin.natAdd k j
  change (∏ i ∈ Finset.Iio t, (if σ i < σ t then 1 else -1 : ℤˣ)) = _
  have hset : (Finset.Iio t).filter (fun i => ¬ σ i < σ t) =
      Finset.univ.filter (fun i => σ t < σ i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hit, hi⟩ => lt_of_le_of_ne (le_of_not_gt hi)
      (fun he => (ne_of_lt hit) (σ.injective he.symm)), fun hti => ⟨?_, not_lt_of_gt hti⟩⟩
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · rw [finSumFinEquiv_apply_left]
      change i.val < k + j.val
      have := i.isLt
      omega
    · rw [finSumFinEquiv_apply_right, hr i, show σ t = Fin.rev (g j) from hr j] at hti
      have h := hg.lt_iff_lt.mp (Fin.rev_lt_rev.mp hti)
      simpa [t] using h
  have hcount : #(Finset.univ.filter (fun i => σ t < σ i)) = #(Finset.Ioi (σ t)) := by
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext i
    rw [Finset.mem_map_equiv]
    simp
  calc
    _ = ∏ i ∈ (Finset.Iio t).filter (fun i => ¬ σ i < σ t), (-1 : ℤˣ) := by
      rw [Finset.prod_filter]
      simp only [ite_not]
    _ = (-1 : ℤˣ) ^ #(Finset.Ioi (σ t)) := by rw [hset, Finset.prod_const, hcount]
    _ = _ := by
      rw [Fin.card_Ioi, show σ t = Fin.rev (g j) from hr j, Fin.val_rev]
      have := (g j).isLt
      congr 1
      omega

set_option maxHeartbeats 600000 in
/-- The pinned crossing takes an ordered exterior basis vector to the
complementary reversed basis vector with coefficient one. -/
theorem crossing_exteriorBasis {L : Type v} [Field L] {n k m : ℕ} (h : k + m = n)
    (U : Set.powersetCard (Fin n) k) :
    crossing h ((Pi.basisFun L (Fin n)).exteriorPower k U) =
      (Pi.basisFun L (Fin n)).exteriorPower m (crossingIndex h U) := by
  classical
  subst n
  let W := crossingIndex rfl U
  let f := Finset.orderEmbOfFin U.1 U.2
  let g := Finset.orderEmbOfFin W.1 W.2
  have hf i : f i ∈ U.1 := Finset.orderEmbOfFin_mem _ _ i
  have hg j : Fin.rev (g j) ∉ U.1 := (mem_crossingIndex rfl U _).mp
    (Finset.orderEmbOfFin_mem _ _ j)
  have hab : Function.Injective (Fin.append f (Fin.rev ∘ g)) := by
    refine Fin.append_injective_iff.mpr ⟨f.injective, Fin.rev_injective.comp g.injective, ?_⟩
    intro i j e
    exact hg j ((show f i = Fin.rev (g j) from e) ▸ hf i)
  let σ : Equiv.Perm (Fin (k + m)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hab)
  have hl i : σ (Fin.castAdd m i) = f i := Fin.append_left _ _ _
  have hr j : σ (Fin.natAdd k j) = Fin.rev (g j) := Fin.append_right _ _ _
  have hs : ((σ.sign : ℤ) : L) = ∏ j : Fin m, (-1 : L) ^ (g j : ℕ) := by
    rw [sign_append_rev f.strictMono g.strictMono σ hl hr]
    push_cast
    rfl
  let y := (Pi.basisFun L (Fin (k + m))).exteriorPower k U
  let z := (Pi.basisFun L (Fin (k + m))).exteriorPower m W
  change crossing rfl y = z
  have hpair : wedgePairing (L := L) rfl y = (exteriorDot (k + m) m z).comp
      (exteriorPower.map m (Matrix.toLin' (signedAntidiagonal (k + m) L))) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, map_apply_ιMulti]
    let N : Matrix (Fin m) (Fin m) L := Matrix.of fun i j => w i (Fin.rev (g j))
    let M : Matrix (Fin (k + m)) (Fin (k + m)) L :=
      Matrix.of (Fin.append (fun j => Pi.basisFun L (Fin (k + m)) (f j)) w)
    have hL : wedgePairing (L := L) rfl y (ιMulti L m w) = M.det := by
      rw [show y = ιMulti L k (fun j => Pi.basisFun L (Fin (k + m)) (f j)) from
        exteriorPower_basisFun_apply U, wedgePairing_eq_of_mul_eq rfl (z := ιMulti L (k + m)
          (Fin.append (fun j => Pi.basisFun L (Fin (k + m)) (f j)) w)), topForm_ιMulti]
      simp only [ιMulti_apply_coe]
      exact ExteriorAlgebra.ιMulti_mul_ιMulti _ _
    have hblock : (M.submatrix id σ).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks 1 0 (Matrix.of fun i j => w i (f j)) N := by
      ext (i | i) (j | j)
      · simp [M, Matrix.one_apply, Pi.single_apply, hl, eq_comm]
      · have hne : Fin.rev (g j) ≠ f i := fun e => hg j (e ▸ hf i)
        simp [M, hr, hne]
      · simp [M, hl]
      · simp [M, hr, N]
    have hdet : N.det = ((σ.sign : ℤ) : L) * M.det := by
      rw [← Matrix.det_permute', ← Matrix.det_submatrix_equiv_self finSumFinEquiv,
        hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have hsign : ((σ.sign : ℤ) : L) * ((σ.sign : ℤ) : L) = 1 := by
      rcases Int.units_eq_one_or σ.sign with hw | hw <;> simp [hw]
    have hR : exteriorDot (k + m) m z
        (ιMulti L m (Matrix.toLin' (signedAntidiagonal (k + m) L) ∘ w)) =
        N.det * ∏ j : Fin m, (-1 : L) ^ (g j : ℕ) := by
      rw [show z = ιMulti L m (fun j => Pi.basisFun L (Fin (k + m)) (g j)) from
        exteriorPower_basisFun_apply W, exteriorDot_ιMulti]
      have hmatrix : (Matrix.of fun i j => Pi.basisFun L (Fin (k + m)) (g j) ⬝ᵥ
          (Matrix.toLin' (signedAntidiagonal (k + m) L) ∘ w) i) =
          N * Matrix.diagonal (fun j => (-1 : L) ^ (g j : ℕ)) := by
        ext i j
        simp [N, Function.comp_apply, Matrix.toLin'_apply, single_dotProduct,
          signedAntidiagonal_mulVec, Matrix.mul_diagonal, mul_comm]
      rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal]
    rw [hL, hR, hdet, ← hs]
    calc
      M.det = (((σ.sign : ℤ) : L) * ((σ.sign : ℤ) : L)) * M.det := by rw [hsign, one_mul]
      _ = _ := by ring
  have hstar : hodgeStar (L := L) rfl y = exteriorPower.map m
      (Matrix.toLin' (signedAntidiagonal (k + m) L).transpose) z := by
    apply (exteriorDot (k + m) m).injective
    refine LinearMap.ext fun x => ?_
    rw [exteriorDot_hodgeStar, hpair, exteriorDot_map, Matrix.transpose_transpose]
    rfl
  rw [crossing_apply, hstar, ← map_toLin'_mul, signedAntidiagonal_mul_transpose, map_toLin'_one]

section MonomialAction

variable {S : Type u} [Fintype S] {n : ℕ} {L : Type v} [Field L]

/-- The cocharacter of an exterior basis vector for the inverse torus action
in the right-frame convention. -/
def frameBasisWeight {k : S → ℕ} (T : ∀ τ, Set.powersetCard (Fin n) (k τ)) :
    ℤ × (S → Fin n → ℤ) :=
  (1, fun τ i => if i ∈ (T τ).1 then 0 else 1)

omit [Fintype S] in
theorem frameBasisWeight_injective {k : S → ℕ} :
    Function.Injective (frameBasisWeight (n := n) (k := k)) := by
  intro U T h
  funext τ
  apply Subtype.ext
  ext i
  have he := congrFun (congrFun (congrArg Prod.snd h) τ) i
  change (if i ∈ (U τ).1 then (0 : ℤ) else 1) = if i ∈ (T τ).1 then 0 else 1 at he
  by_cases hu : i ∈ (U τ).1 <;> by_cases ht : i ∈ (T τ).1 <;> simp_all

omit [Fintype S] in
private theorem basisWeight_add_frameBasisWeight {k : S → ℕ}
    (T : ∀ τ, Set.powersetCard (Fin n) (k τ)) :
    basisWeight T + frameBasisWeight T = 0 := by
  refine Prod.ext rfl (funext fun τ => funext fun i => ?_)
  change ((if i ∈ (T τ).1 then (0 : ℤ) else -1) + (if i ∈ (T τ).1 then 0 else 1)) = 0
  split_ifs <;> decide

variable (h : S × Bool → ℕ) (hsum : ∀ τ, h (τ, true) + h (τ, false) = n)

omit [Fintype S] in
include hsum in
/-- The cocharacters of the inverse torus action are precisely the binary
vectors with the prescribed numbers of ones and multiplier exponent one. -/
theorem exists_frameBasisWeight_iff (a : ℤ × (S → Fin n → ℤ)) :
    (∃ T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ), frameBasisWeight T = a) ↔
      a.1 = 1 ∧ (∀ τ i, a.2 τ i = 0 ∨ a.2 τ i = 1) ∧
        ∀ τ, (Finset.univ.filter fun i => a.2 τ i = 1).card = h (τ, true) := by
  classical
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨rfl, fun τ i => ?_, fun τ => ?_⟩
    · change (if i ∈ (T τ).1 then (0 : ℤ) else 1) = 0 ∨
        (if i ∈ (T τ).1 then (0 : ℤ) else 1) = 1
      split_ifs <;> simp
    · have hset : Finset.univ.filter (fun i => (frameBasisWeight T).2 τ i = 1) = (T τ).1ᶜ := by
        ext i
        by_cases hi : i ∈ (T τ).1 <;> simp [frameBasisWeight, hi]
      rw [hset, Finset.card_compl, Fintype.card_fin, (T τ).2]
      change n - h (τ, false) = h (τ, true)
      have := hsum τ
      omega
  · rintro ⟨ha, hb, hc⟩
    let T (τ : S) : Set.powersetCard (Fin n) (hodgeDegrees h τ) :=
      ⟨(Finset.univ.filter fun i => a.2 τ i = 1)ᶜ, by
        change ((Finset.univ.filter fun i => a.2 τ i = 1)ᶜ).card = h (τ, false)
        rw [Finset.card_compl, Fintype.card_fin, hc]
        have := hsum τ
        omega⟩
    refine ⟨T, Prod.ext ha.symm (funext fun τ => funext fun i => ?_)⟩
    rcases hb τ i with hi | hi <;> simp [frameBasisWeight, T, hi]

variable (H : CMPerm S) (hH : ∀ x, h ((H : Equiv.Perm (S × Bool)) x) = h x)

private def frobBasisIndex (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ))
    (τ' : S) : Set.powersetCard (Fin n) (hodgeDegrees h τ') :=
  let τ := (CMPerm.base H).symm τ'
  if hc : CMPerm.crosses H τ = true then
    crossingIndex (by simpa [τ] using hodge_add_of_crosses h hsum H hH hc) (T τ)
  else
    ⟨(T τ).1, (T τ).2.trans (by simpa [τ] using
      (hodge_eq_of_not_crosses h H hH hc).symm)⟩

private theorem exteriorBasis_cast {k m : ℕ} (e : k = m)
    (T : Set.powersetCard (Fin n) k) :
    LinearEquiv.ofEq _ _ (congrArg (fun j => ⋀[L]^j (Fin n → L)) e)
      ((Pi.basisFun L (Fin n)).exteriorPower k T) =
        (Pi.basisFun L (Fin n)).exteriorPower m ⟨T.1, T.2.trans e⟩ := by
  subst m
  rfl

private theorem frobOp_basisIndex (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    frobOp h hsum H hH (kottwitzBasis n L (hodgeDegrees h) T) =
      kottwitzBasis n L (hodgeDegrees h) (frobBasisIndex h hsum H hH T) := by
  simp only [kottwitzBasis, Basis.piTensorProduct_apply, frobOp_tprod]
  congr 1
  funext τ'
  unfold factorEquiv frobBasisIndex
  dsimp only
  split_ifs
  · exact crossing_exteriorBasis _ _
  · rename_i hn
    exact exteriorBasis_cast (L := L)
      (by simpa using (hodge_eq_of_not_crosses h H hH hn).symm)
      (T ((CMPerm.base H).symm τ'))

/-- Frobenius permutes the standard exterior tensor basis. -/
def frobBasisPerm : Equiv.Perm (∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) := by
  classical
  refine Equiv.ofBijective (frobBasisIndex h hsum H hH) (Finite.injective_iff_bijective.mp ?_)
  intro x y he
  let b := kottwitzBasis n ℚ (hodgeDegrees h)
  apply b.injective
  apply (frobOp h hsum H hH (L := ℚ)).injective
  exact (frobOp_basisIndex h hsum H hH x).trans
    ((congrArg b he).trans (frobOp_basisIndex h hsum H hH y).symm)

theorem frobOp_basis (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    frobOp h hsum H hH (kottwitzBasis n L (hodgeDegrees h) T) =
      kottwitzBasis n L (hodgeDegrees h) (frobBasisPerm h hsum H hH T) :=
  frobOp_basisIndex h hsum H hH T

private theorem cocharPullback_frobBasisPerm (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    cocharPullback n H (frameBasisWeight (frobBasisPerm h hsum H hH T)) = frameBasisWeight T := by
  refine Prod.ext rfl (funext fun τ => funext fun i => ?_)
  rw [cocharPullback_apply]
  simp only [frameBasisWeight, frobBasisPerm, Equiv.ofBijective_apply]
  have hset (τ' : S) :
      (frobBasisIndex h hsum H hH T τ').1 =
        if CMPerm.crosses H ((CMPerm.base H).symm τ') then
          ((T ((CMPerm.base H).symm τ')).1)ᶜ.map Fin.revPerm.toEmbedding
        else (T ((CMPerm.base H).symm τ')).1 := by
    unfold frobBasisIndex
    dsimp only
    split_ifs <;> rfl
  have ht := hset (CMPerm.base H τ)
  rw [Equiv.symm_apply_apply] at ht
  rw [ht]
  by_cases hc : CMPerm.crosses H τ = true
  · simp only [ite_eq_left hc, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev,
      Finset.mem_compl]
    by_cases hi : i ∈ (T τ).1 <;> simp [hi]
  · simp only [ite_eq_right hc]

theorem frameBasisWeight_frobBasisPerm_symm
    (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    frameBasisWeight ((frobBasisPerm h hsum H hH).symm T) =
      cocharPullback n H (frameBasisWeight T) := by
  simpa only [Equiv.apply_symm_apply] using
    (cocharPullback_frobBasisPerm h hsum H hH ((frobBasisPerm h hsum H hH).symm T)).symm

private theorem frameBasisWeight_frobBasisPerm_symm_pow (j : ℕ)
    (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    frameBasisWeight (((frobBasisPerm h hsum H hH)⁻¹ ^ j) T) =
      cocharPullback n (H ^ j) (frameBasisWeight T) := by
  induction j generalizing T with
  | zero => simp [cocharPullback_one]
  | succ j ih =>
    let P := frobBasisPerm h hsum H hH
    have hp : (P⁻¹ ^ (j + 1)) T = (P⁻¹ ^ j) (P.symm T) := by
      rw [pow_succ, Equiv.Perm.mul_apply]
      rfl
    rw [hp, ih, frameBasisWeight_frobBasisPerm_symm, ← cocharPullback_mul, ← pow_succ']

omit [Fintype S] in
private theorem normCochar_add_length (G : CMPerm S) (i j : ℕ) (a : ℤ × (S → Fin n → ℤ)) :
    normCochar n G (i + j) a = normCochar n G i a +
      normCochar n G j (cocharPullback n (G ^ i) a) := by
  simp only [normCochar, Finset.sum_range_add, pow_add, cocharPullback_mul]

variable (G : CMPerm S) (f : ℕ)
  (hGf : ∀ x, h (((G ^ f : CMPerm S) : Equiv.Perm (S × Bool)) x) = h x)

private theorem frameFrobenius_basis (s : Lˣ) (t : Lˣ × (S → Fin n → Lˣ))
    (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    (kottwitzFrameFrobenius h hsum G f hGf s (torusElement t)).toLinearMap
        (kottwitzBasis n L (hodgeDegrees h) T) =
      ((s : L) ^ (f * hodgeDim h) * (cocharPairing t (normCochar n G f (frameBasisWeight T)) : L)) •
        kottwitzBasis n L (hodgeDegrees h) ((frobBasisPerm h hsum (G ^ f) hGf).symm T) := by
  let b := kottwitzBasis n L (hodgeDegrees h)
  let R := kottwitzRep h hsum (G ^ f) hGf (frobeniusElement G f (torusElement t))
  let U := (frobBasisPerm h hsum (G ^ f) hGf).symm T
  rw [kottwitzFrameFrobenius_eq, LinearMap.smul_apply, LinearEquiv.coe_coe, mul_smul]
  congr 1
  change R.symm (b T) = (cocharPairing t (normCochar n G f (frameBasisWeight T)) : L) • b U
  apply R.injective
  rw [R.apply_symm_apply, map_smul]
  have hR : R (b U) = (cocharPairing (torusNorm G t f) (basisWeight T) : L) • b T := by
    dsimp only [R, b]
    rw [frobeniusElement, map_mul, LinearEquiv.mul_apply, kottwitzRep_inl, kottwitzRep_frob,
      frobOp_basis, show frobBasisPerm h hsum (G ^ f) hGf U = T from Equiv.apply_symm_apply _ _,
      frobNorm_torusElement, dualRep_torusElement_basis]
  rw [hR, smul_smul, ← cocharPairing_torusNorm, ← Units.val_mul, ← cocharPairing_add,
    add_comm, basisWeight_add_frameBasisWeight, cocharPairing_zero, Units.val_one, one_smul]

private theorem frameFrobenius_pow_basis (s : Lˣ) (t : Lˣ × (S → Fin n → Lˣ))
    (j : ℕ) (T : ∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)) :
    ((kottwitzFrameFrobenius h hsum G f hGf s (torusElement t)).toLinearMap ^ j)
        (kottwitzBasis n L (hodgeDegrees h) T) =
      ((s : L) ^ (f * j * hodgeDim h) *
        (cocharPairing t (normCochar n G (f * j) (frameBasisWeight T)) : L)) •
        kottwitzBasis n L (hodgeDegrees h) (((frobBasisPerm h hsum (G ^ f) hGf)⁻¹ ^ j) T) := by
  induction j generalizing T with
  | zero => simp [normCochar, cocharPairing_zero]
  | succ j ih =>
    let P := frobBasisPerm h hsum (G ^ f) hGf
    have hp : (P⁻¹ ^ (j + 1)) T = (P⁻¹ ^ j) (P.symm T) := by
      rw [pow_succ, Equiv.Perm.mul_apply]
      rfl
    rw [hp, pow_succ, Module.End.mul_apply, frameFrobenius_basis, map_smul, ih, smul_smul]
    rw [frameBasisWeight_frobBasisPerm_symm, Nat.mul_succ, add_comm (f * j) f,
      normCochar_add_length, cocharPairing_add, Units.val_mul, add_mul, pow_add]
    congr 1
    ac_rfl

/-- The trace of the `j`th right-frame Frobenius power is the sum of the
normalized norm weights of the Frobenius-fixed exterior basis indices. -/
theorem trace_frameFrobenius_pow (s : Lˣ) (t : Lˣ × (S → Fin n → Lˣ)) (j : ℕ) :
    LinearMap.trace L (KottwitzSpace S n L (hodgeDegrees h))
        ((kottwitzFrameFrobenius h hsum G f hGf s (torusElement t)).toLinearMap ^ j) =
      (s : L) ^ (f * j * hodgeDim h) * ∑ T : (∀ τ, Set.powersetCard (Fin n) (hodgeDegrees h τ)),
        if cocharPullback n (G ^ (f * j)) (frameBasisWeight T) = frameBasisWeight T then
          (cocharPairing t (normCochar n G (f * j) (frameBasisWeight T)) : L) else 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace L (kottwitzBasis n L (hodgeDegrees h))]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [LinearMap.toMatrix_apply, frameFrobenius_pow_basis, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply]
  have he := frameBasisWeight_frobBasisPerm_symm_pow h hsum (G ^ f) hGf j T
  rw [← pow_mul] at he
  simp only [← he, frameBasisWeight_injective.eq_iff]
  split_ifs <;> simp [smul_eq_mul]

end MonomialAction

end Langlands.Shimura.KottwitzDual
