import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.NormalizedIntertwining.CocycleWeyl
import Langlands.Group.GL.InversionUnipotentHaar

/-! # Archimedean Weyl representatives and product measure in inversion coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric MeasureTheory

variable {F : Type} [RCLike F]
variable {N : ℕ} (B : BlockShape N)

private theorem titsExponent_mul {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (h : permutationInversionCount n (x * y) =
      permutationInversionCount n x + permutationInversionCount n y) (i : Fin n) :
    titsExponent (x * y) i = titsExponent x (y i) + titsExponent y i := by
  let A := Finset.univ.filter fun j => i < j ∧ y j < y i
  let C := (Finset.univ.filter fun k => y i < k ∧ x k < x (y i)).map y.symm.toEmbedding
  obtain ⟨hs, hd⟩ := permutationInversions_mul_of_length_additive x y h
  have hc : ∀ j, j ∈ C ↔
      (i, j) ∈ (permutationInversions n x).map (permutationOnPairs y.symm).toEmbedding := by
    intro j
    simp only [C, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_permutationInversions_iff]
    rfl
  have ha : ∀ j, j ∈ A ↔ (i, j) ∈ permutationInversions n y := by
    intro j
    simp [A, mem_permutationInversions_iff]
  have he : Finset.univ.filter (fun j => i < j ∧ (x * y) j < (x * y) i) = A ∪ C := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ha, hc]
    rw [← mem_permutationInversions_iff n (x * y) (i, j), hs, Finset.mem_union]
  have hac : Disjoint A C := Finset.disjoint_left.mpr fun j hA hC =>
    Finset.disjoint_left.mp hd ((ha _).mp hA) ((hc _).mp hC)
  unfold titsExponent
  rw [he, Finset.card_union_of_disjoint hac, add_comm]
  dsimp only [C, A]
  rw [Finset.card_map]

variable (F) in
private theorem titsSign_mul_entry {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : GeneralLinear n F) (i j : Fin n) :
    (titsSign F w * g) i j = (-1 : F) ^ titsExponent w i * g i j := by
  exact Matrix.diagonal_mul _ _ _ _

variable (F) in
private theorem mul_titsSign_entry {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : GeneralLinear n F) (i j : Fin n) :
    (g * titsSign F w) i j = g i j * (-1 : F) ^ titsExponent w j := by
  exact Matrix.mul_diagonal _ _ _ _

variable (F) in
private theorem titsSign_inv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (titsSign F w)⁻¹ = titsSign F w :=
  Units.ext rfl

variable (F) in
private theorem titsSign_conj_entry {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : GeneralLinear n F) (i j : Fin n) :
    (titsSign F w * g * (titsSign F w)⁻¹) i j =
      (-1 : F) ^ (titsExponent w i + titsExponent w j) * g i j := by
  rw [titsSign_inv F, mul_titsSign_entry F, titsSign_mul_entry F, pow_add]
  ring

variable (F) in
private theorem titsLift_mul_of_length_additive {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (h : permutationInversionCount n (x * y) =
      permutationInversionCount n x + permutationInversionCount n y) :
    titsLift F (x * y) = titsLift F x * titsLift F y := by
  unfold titsLift
  rw [map_mul]
  apply Units.ext
  ext i j
  change ((permutation n F x * permutation n F y) * titsSign F (x * y)) i j =
    ((permutation n F x * titsSign F x) *
      (permutation n F y * titsSign F y)) i j
  rw [mul_titsSign_entry F, permutation_mul_entry, mul_assoc (permutation n F x),
    permutation_mul_entry, titsSign_mul_entry F, mul_titsSign_entry F, permutation_entry]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  split_ifs with hij
  · rw [titsExponent_mul h, pow_add, hij]
  · rfl

variable (F) in
/-- The archimedean Tits representatives multiply when the lengths add. -/
theorem weylRepresentative_mul_of_length_additive {σ τ : Equiv.Perm (Fin B.length)}
    (h : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    weylRepresentative F B (τ * σ) = weylRepresentative F (permutedShape B σ) τ *
      weylRepresentative F B σ := by
  change titsLift F (coordinatePerm B (τ * σ)) =
    titsLift F (coordinatePerm (permutedShape B σ) τ) * titsLift F (coordinatePerm B σ)
  rw [coordinatePerm_mul, titsLift_mul_of_length_additive F (coordinatePerm_length_additive B h)]

private theorem titsExponent_coordinatePerm_simpleReflection {k k' : Fin B.length}
    (hk : k.val + 1 = k'.val) (i : Fin N) :
    titsExponent (coordinatePerm B (simpleReflection k k')) i =
      if blockIndex B i = k then B.size k' else 0 := by
  have hkk' : k < k' := by
    change k.val < k'.val
    omega
  have hinv (j : Fin N) :
      i < j ∧ coordinatePerm B (simpleReflection k k') j <
        coordinatePerm B (simpleReflection k k') i ↔
      blockIndex B i = k ∧ blockIndex B j = k' := by
    rw [and_congr_right (fun h => (mem_reversedPairs_of_lt h).symm),
      mem_reversedPairs_coordinatePerm_iff, mem_reversedPairs_simpleReflection hk]
    constructor
    · rintro ⟨hij, h | h⟩
      · exact h
      · have hle := blockIndex_monotone B hij.le
        rw [h.1, h.2] at hle
        exact (not_le_of_gt hkk' hle).elim
    · rintro ⟨hi, hj⟩
      have hlt : blockIndex B i < blockIndex B j := by simpa [hi, hj] using hkk'
      exact ⟨(coordinate_lt_iff_of_blockIndex_ne B hlt.ne).2 hlt, Or.inl ⟨hi, hj⟩⟩
  unfold titsExponent
  by_cases hi : blockIndex B i = k
  · rw [ite_eq_left hi]
    have hfilter :
        (Finset.univ.filter fun j =>
          i < j ∧ coordinatePerm B (simpleReflection k k') j <
            coordinatePerm B (simpleReflection k k') i) =
        Finset.univ.map (B.index k') := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinv, hi]
      constructor
      · intro hj
        obtain ⟨⟨b, a⟩, rfl⟩ := B.indexEquiv.surjective j
        change blockIndex B (B.index b a) = k' at hj
        rw [blockIndex_index] at hj
        subst b
        exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
      · intro hj
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
        exact blockIndex_index B k' a
    rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hi, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hi ((hinv j).mp (Finset.mem_filter.mp hj).2).1

variable (F) in
/-- The two signed lifts of an adjacent block swap compose to a block central diagonal.
Each swapped block acquires one factor of `-1` for every coordinate in the other block. -/
theorem weylRepresentative_simpleReflection_mul {k k' : Fin B.length}
    (hk : k.val + 1 = k'.val) :
    (↑(weylRepresentative F (permutedShape B (simpleReflection k k'))
        (simpleReflection k k') * weylRepresentative F B (simpleReflection k k')) :
        Matrix (Fin N) (Fin N) F) =
      Matrix.diagonal fun i =>
        (-1 : F) ^ (if blockIndex B i = k then B.size k'
          else if blockIndex B i = k' then B.size k else 0) := by
  let r := simpleReflection k k'
  let x := coordinatePerm (permutedShape B r) r
  let y := coordinatePerm B r
  have hyx : x * y = 1 := by
    change coordinatePerm (permutedShape B r) r * coordinatePerm B r = 1
    rw [← coordinatePerm_mul, show r * r = 1 from Equiv.swap_mul_self _ _]
    apply Equiv.ext
    intro i
    obtain ⟨⟨b, a⟩, rfl⟩ := B.indexEquiv.surjective i
    exact B.blockPermutation_index 1 b a
  have hxy : x⁻¹ = y := by rw [← inv_mul_cancel_left x y, hyx, mul_one]
  have hrk (i : Fin N) : r (blockIndex B i) = k ↔ blockIndex B i = k' := by
    have hright : r k' = k := Equiv.swap_apply_right _ _
    rw [← hright, r.injective.eq_iff]
  have hsize : (permutedShape B r).size k' = B.size k := by
    change B.size ((Equiv.swap k k')⁻¹ k') = B.size k
    rw [Equiv.swap_inv, Equiv.swap_apply_right]
  have hne : k ≠ k' := by
    intro h
    subst k'
    omega
  have hsign (i : Fin N) :
      titsExponent x (y i) + titsExponent y i =
        if blockIndex B i = k then B.size k' else if blockIndex B i = k' then B.size k else 0 := by
    let k₀ : Fin (permutedShape B r).length := k
    have hx : titsExponent x (y i) =
        if blockIndex (permutedShape B r) (y i) = k₀ then (permutedShape B r).size k' else 0 :=
      titsExponent_coordinatePerm_simpleReflection (permutedShape B r) hk (y i)
    have hy : titsExponent y i = if blockIndex B i = k then B.size k' else 0 :=
      titsExponent_coordinatePerm_simpleReflection B hk i
    have hblock : blockIndex (permutedShape B r) (y i) = r (blockIndex B i) :=
      blockIndex_coordinatePerm B r i
    have hblockeq : blockIndex (permutedShape B r) (y i) = k₀ ↔ blockIndex B i = k' :=
      (congrArg (· = k) hblock).to_iff.trans (hrk i)
    have htransport : titsExponent x (y i) =
        if blockIndex B i = k' then B.size k else 0 := by
      by_cases hj : blockIndex B i = k'
      · exact hx.trans ((ite_eq_left (hblockeq.mpr hj)).trans
          (hsize.trans (ite_eq_left hj).symm))
      · exact hx.trans ((ite_eq_right (fun h => hj (hblockeq.mp h))).trans
          (ite_eq_right hj).symm)
    rw [htransport, hy]
    by_cases hi : blockIndex B i = k
    · simp [hi, hne]
    · simp [hi]
  ext i j
  change ((permutation N F x * titsSign F x) * (permutation N F y * titsSign F y)) i j =
    Matrix.diagonal (fun a =>
      (-1 : F) ^ (if blockIndex B a = k then B.size k'
        else if blockIndex B a = k' then B.size k else 0)) i j
  rw [mul_assoc (permutation N F x), permutation_mul_entry, titsSign_mul_entry F,
    mul_titsSign_entry F, permutation_entry, hxy]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, one_mul, Matrix.diagonal_apply_eq, ← pow_add, hsign]
  · simp [hij, Ne.symm hij, y.injective.eq_iff]

variable (σ : Equiv.Perm (Fin B.length))

private def rootOfBlockCoordinate (d : InversionCoordinates B σ) :
    InversionRoot (coordinatePerm B σ) :=
  let C := permutedShape B σ
  ⟨(C.index d.1.1.1.1 d.2.1, C.index d.1.1.1.2 d.2.2), by
    rw [isInversionRoot_coordinatePerm_iff, blockIndex_index, blockIndex_index]
    exact ⟨d.1.1.2, d.1.2⟩⟩

/-- Every ambient inversion root is an entry of a unique inverted block. -/
private def blockCoordinateEquiv : InversionCoordinates B σ ≃ InversionRoot (coordinatePerm B σ) :=
  Equiv.ofBijective (rootOfBlockCoordinate B σ) (by
    let C := permutedShape B σ
    constructor
    · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, h⟩, ⟨a, b⟩⟩ ⟨⟨⟨⟨k, l⟩, hkl⟩, h'⟩, ⟨c, d⟩⟩ he
      have ha : (⟨i, a⟩ : C.Index) = ⟨k, c⟩ :=
        C.indexEquiv.injective (congrArg (fun r => r.val.1) he)
      have hb : (⟨j, b⟩ : C.Index) = ⟨l, d⟩ :=
        C.indexEquiv.injective (congrArg (fun r => r.val.2) he)
      obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp ha
      obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.mp hb
      cases eq_of_heq ha
      cases eq_of_heq hb
      rfl
    · rintro ⟨⟨i, j⟩, h⟩
      obtain ⟨⟨k, a⟩, rfl⟩ := C.indexEquiv.surjective i
      obtain ⟨⟨l, b⟩, rfl⟩ := C.indexEquiv.surjective j
      rw [isInversionRoot_coordinatePerm_iff,
        show C.indexEquiv ⟨k, a⟩ = C.index k a from rfl,
        show C.indexEquiv ⟨l, b⟩ = C.index l b from rfl,
        blockIndex_index, blockIndex_index] at h
      exact ⟨⟨⟨⟨(k, l), h.1⟩, h.2⟩, (a, b)⟩, rfl⟩)

private def rootEquiv {w : Equiv.Perm (Fin N)} (h : coordinatePerm B σ = w) :
    InversionCoordinates B σ ≃ InversionRoot w :=
  (blockCoordinateEquiv B σ).trans (Equiv.cast (congrArg InversionRoot h))

private theorem inversionRadical_rootEquiv {w : Equiv.Perm (Fin N)}
    (h : coordinatePerm B σ = w) (X : InversionRoot w → F) :
    inversionRadical F B σ (X ∘ rootEquiv B σ h) = ((inversionCoordinates w).symm X).val := by
  subst w
  let C := permutedShape B σ
  apply Units.ext
  ext i j
  obtain ⟨⟨k, a⟩, rfl⟩ := C.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := C.indexEquiv.surjective j
  change inversionRadical F B σ (X ∘ rootEquiv B σ rfl) (C.index k a) (C.index l b) =
    ((inversionCoordinates (coordinatePerm B σ)).symm X).val (C.index k a) (C.index l b)
  rw [inversionCoordinates_symm_entry]
  have hr : IsInversionRoot (coordinatePerm B σ) (C.index k a, C.index l b) ↔
      k < l ∧ σ⁻¹ l < σ⁻¹ k := by
    rw [isInversionRoot_coordinatePerm_iff, blockIndex_index, blockIndex_index]
    exact Iff.rfl
  let Y : C.RadicalCoordinates F := fun ij d e =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then (X ∘ rootEquiv B σ rfl) ⟨⟨ij, h⟩, (d, e)⟩ else 0
  change C.radicalMatrix F Y (C.index k a) (C.index l b) = _
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [C.radicalMatrix_apply_upper _ Y hkl]
    dsimp only [Y]
    by_cases hσ : σ⁻¹ l < σ⁻¹ k
    · rw [dite_eq_left hσ, dite_eq_left (hr.mpr ⟨hkl, hσ⟩)]
      rfl
    · rw [dite_eq_right hσ, dite_eq_right (fun h => hσ (hr.mp h).2),
        ite_eq_right (C.index_lt_index_of_block_lt hkl a b).ne]
  · rw [BlockShape.radicalMatrix_apply_same,
      dite_eq_right (fun h => (lt_irrefl k) (hr.mp h).1)]
    by_cases hab : a = b
    · subst b
      simp
    · simp only [ite_eq_right hab, ite_eq_right (fun h => hab ((C.index k).injective h))]
  · rw [BlockShape.radicalMatrix_apply_lower _ _ _ hlk,
      dite_eq_right (fun h => (not_lt_of_gt hlk) (hr.mp h).1),
      ite_eq_right (C.index_lt_index_of_block_lt hlk b a).ne']

private theorem inversionRadical_eq (X : InversionCoordinates B σ → F) :
    inversionRadical F B σ X =
      ((inversionCoordinates (coordinatePerm B σ)).symm (X ∘ (rootEquiv B σ rfl).symm)).val := by
  have he : (X ∘ (rootEquiv B σ rfl).symm) ∘ rootEquiv B σ rfl = X := by
    funext c
    exact congrArg X ((rootEquiv B σ rfl).symm_apply_apply c)
  simpa only [he] using inversionRadical_rootEquiv B σ rfl
    (X ∘ (rootEquiv B σ rfl).symm)

private def signedCoordinates (w v : Equiv.Perm (Fin N)) (X : InversionRoot v → F) :
    InversionRoot v → F :=
  fun r => (-1 : F) ^ (titsExponent w r.1.1 + titsExponent w r.1.2) * X r

private theorem signedCoordinates_radical (w v : Equiv.Perm (Fin N))
    (X : InversionRoot v → F) :
    ((inversionCoordinates v).symm (signedCoordinates w v X)).val =
      titsSign F w * ((inversionCoordinates v).symm X).val * (titsSign F w)⁻¹ := by
  apply Units.ext
  ext i j
  rw [titsSign_conj_entry F]
  simp only [inversionCoordinates_symm_entry]
  split_ifs with h hij
  · rfl
  · subst j
    simp [← two_mul, pow_mul]
  · simp

variable [MeasurableSpace F] [BorelSpace F]

private theorem measurePreserving_signedCoordinates (μ : Measure F)
    [SigmaFinite μ] [μ.IsNegInvariant] (w v : Equiv.Perm (Fin N)) :
    MeasurePreserving (signedCoordinates w v)
      (Measure.pi fun _ : InversionRoot v => μ) (Measure.pi fun _ : InversionRoot v => μ) := by
  apply measurePreserving_pi
  intro r
  rcases neg_one_pow_eq_or F (titsExponent w r.1.1 + titsExponent w r.1.2) with h | h
  · rw [h]
    have he : (HMul.hMul (1 : F) : F → F) = id := funext one_mul
    exact he.symm ▸ MeasurePreserving.id μ
  · rw [h]
    have he : (HMul.hMul (-1 : F) : F → F) = Neg.neg := funext neg_one_mul
    exact he.symm ▸ Measure.measurePreserving_neg μ

variable {σ} {τ : Equiv.Perm (Fin B.length)}
variable (h : permutationInversionCount B.length (τ * σ) =
  permutationInversionCount B.length τ + permutationInversionCount B.length σ)

include h in
set_option maxHeartbeats 1400000 in
/-- If the lengths add, the product `(w_τ n₁ w_τ⁻¹)n₂` is parametrized by the full inversion
coordinates, with the original product measure. -/
theorem exists_inversionProduct (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] :
    ∃ c : ((InversionCoordinates B σ → F) ×
      (InversionCoordinates (permutedShape B σ) τ → F)) →
        (InversionCoordinates B (τ * σ) → F),
      MeasurePreserving c
        ((Measure.pi fun _ : InversionCoordinates B σ => μ).prod
          (Measure.pi fun _ : InversionCoordinates (permutedShape B σ) τ => μ))
        (Measure.pi fun _ : InversionCoordinates B (τ * σ) => μ) ∧
      ∀ X, inversionRadical F B (τ * σ) (c X) =
        weylRepresentative F (permutedShape B σ) τ * inversionRadical F B σ X.1 *
          (weylRepresentative F (permutedShape B σ) τ)⁻¹ *
          inversionRadical F (permutedShape B σ) τ X.2 := by
  let C := permutedShape B σ
  let v := coordinatePerm B σ
  let w := coordinatePerm C τ
  let e₁ := rootEquiv B σ rfl
  let e₂ := rootEquiv C τ rfl
  let e₃ := rootEquiv B (τ * σ) (coordinatePerm_mul B σ τ)
  let m₁ := MeasurableEquiv.piCongrLeft (fun _ : InversionRoot v => F) e₁
  let m₂ := MeasurableEquiv.piCongrLeft (fun _ : InversionRoot w => F) e₂
  let m₃ := MeasurableEquiv.piCongrLeft
    (fun _ : InversionCoordinates B (τ * σ) => F) e₃.symm
  let ha : permutationInversionCount N (w * v) =
      permutationInversionCount N w + permutationInversionCount N v :=
    coordinatePerm_length_additive B h
  let m₄ (X : (InversionRoot v → F) × (InversionRoot w → F)) :=
    inversionCoordinates (w * v) (inversionProduct ha
      ((inversionCoordinates v).symm X.1) ((inversionCoordinates w).symm X.2))
  let c₁ := Prod.map m₁ m₂
  let c₂ := Prod.map (signedCoordinates (F := F) w v) (id : (InversionRoot w → F) → _)
  let c := m₃ ∘ m₄ ∘ c₂ ∘ c₁
  refine ⟨c, ?_, ?_⟩
  · have hm₁ : MeasurePreserving m₁ (Measure.pi fun _ : InversionCoordinates B σ => μ)
        (Measure.pi fun _ : InversionRoot v => μ) :=
      measurePreserving_piCongrLeft (fun _ : InversionRoot v => μ) e₁
    have hm₂ : MeasurePreserving m₂ (Measure.pi fun _ : InversionCoordinates C τ => μ)
        (Measure.pi fun _ : InversionRoot w => μ) :=
      measurePreserving_piCongrLeft (fun _ : InversionRoot w => μ) e₂
    have hm₃ : MeasurePreserving m₃ (Measure.pi fun _ : InversionRoot (w * v) => μ)
        (Measure.pi fun _ : InversionCoordinates B (τ * σ) => μ) :=
      measurePreserving_piCongrLeft (fun _ : InversionCoordinates B (τ * σ) => μ) e₃.symm
    have hm₄ : MeasurePreserving m₄
        ((Measure.pi fun _ : InversionRoot v => μ).prod (Measure.pi fun _ : InversionRoot w => μ))
        (Measure.pi fun _ : InversionRoot (w * v) => μ) :=
      inversionProduct_measurePreserving ha μ
    have hsign := (measurePreserving_signedCoordinates μ w v).prod
      (MeasurePreserving.id (Measure.pi fun _ : InversionRoot w => μ))
    exact hm₃.comp (hm₄.comp (hsign.comp (hm₁.prod hm₂)))
  · intro X
    have he (Y : InversionRoot (w * v) → F) : m₃ Y = Y ∘ e₃ := by
      funext i
      obtain ⟨j, rfl⟩ := e₃.symm.surjective i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply e₃.symm (β := fun _ => F) Y j
    have hm₁ : m₁ X.1 = X.1 ∘ e₁.symm := by
      funext i
      obtain ⟨j, rfl⟩ := e₁.surjective i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply e₁ (β := fun _ => F) X.1 j
    have hm₂ : m₂ X.2 = X.2 ∘ e₂.symm := by
      funext i
      obtain ⟨j, rfl⟩ := e₂.surjective i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply e₂ (β := fun _ => F) X.2 j
    have hr₂ : ((inversionCoordinates w).symm (X.2 ∘ e₂.symm)).val =
        inversionRadical F C τ X.2 :=
      (inversionRadical_eq C τ X.2).symm
    change inversionRadical F B (τ * σ) (m₃ (inversionCoordinates (w * v) (inversionProduct ha
      ((inversionCoordinates v).symm (signedCoordinates w v (m₁ X.1)))
      ((inversionCoordinates w).symm (m₂ X.2))))) = _
    rw [he, inversionRadical_rootEquiv, Homeomorph.symm_apply_apply, inversionProduct_val,
      signedCoordinates_radical, hm₁, hm₂, ← inversionRadical_eq B σ X.1, hr₂]
    change _ = titsLift F w * inversionRadical F B σ X.1 * (titsLift F w)⁻¹ *
      inversionRadical F C τ X.2
    unfold titsLift
    group

end Langlands.NormalizedIntertwining.Archimedean
