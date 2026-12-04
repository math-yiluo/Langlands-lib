import Langlands.Covering.KazhdanPatterson.KPSimpleCompositeScalar
import Langlands.Covering.KazhdanPatterson.KPRankOneBruhat
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacterWeylTwist

/-! # The torus factor of the composite of the two operators of a simple reflection -/

noncomputable section

open scoped NNReal commutatorElement

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (lt_of_succ ne_of_succ simpleRootUnique)
open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Torus pairings with a single entry -/

section Pairing

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}

omit [Field F] in
theorem kpRootDiagonal_prod_eq_one {F : Type*} [Field F] (i j : Fin r) (x : Fˣ) :
    ∏ l, kpRootDiagonal i j x l = 1 := by
  simp only [kpRootDiagonal_apply_eq, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_pi_mulSingle', Finset.mem_univ, ite_true, mul_inv_cancel]

/-- The torus pairing of a root diagonal tuple with a tuple supported at the second position. -/
theorem torusPairing_kpRootDiagonal_mulSingle (H : Fˣ →* Fˣ →* A) (c : ℤ) {i j : Fin r}
    (hij : i < j) (x b : Fˣ) :
    torusPairing H c (kpRootDiagonal i j x) (Pi.mulSingle j b) = H x b := by
  classical
  rw [torusPairing_apply, kpRootDiagonal_prod_eq_one, map_one, MonoidHom.one_apply, one_zpow,
    mul_one]
  rw [Finset.prod_eq_single_of_mem (i, j) (by simpa using hij)]
  · simp [kpRootDiagonal_apply hij.ne]
  · intro q hq hqp
    by_cases h2 : q.2 = j
    · have h1 : q.1 ≠ i := fun h1 => hqp (Prod.ext h1 h2)
      have h1' : q.1 ≠ j := fun h => (Finset.mem_filter.mp hq).2.ne (h.trans h2.symm)
      simp [kpRootDiagonal_apply hij.ne, h1, h1']
    · simp [Pi.mulSingle_eq_of_ne h2]

/-- The torus pairing of a tuple supported at the second position with a root diagonal tuple. -/
theorem torusPairing_mulSingle_kpRootDiagonal (H : Fˣ →* Fˣ →* A) (c : ℤ) {i j : Fin r}
    (hij : i < j) (x b : Fˣ) :
    torusPairing H c (Pi.mulSingle j b) (kpRootDiagonal i j x) = 1 := by
  classical
  rw [torusPairing_apply, kpRootDiagonal_prod_eq_one, map_one, one_zpow, mul_one]
  refine Finset.prod_eq_one fun q hq => ?_
  have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
  by_cases h1 : q.1 = j
  · have h2i : q.2 ≠ i := fun h => absurd (h1 ▸ h ▸ hq') (not_lt.mpr hij.le)
    have h2j : q.2 ≠ j := fun h => hq'.ne (h1.trans h.symm)
    simp [kpRootDiagonal_apply hij.ne, h2i, h2j]
  · simp [Pi.mulSingle_eq_of_ne h1]

end Pairing

/-! ### The middle factor -/

section Cover

variable {F : Type u} [Field F] {m n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

/-- The canonical lift of `1 + a E_{k k'}` through the lifted upper unipotent group is the
canonical root lift. -/
theorem kpTransvectionLift_eq_kpCanonicalRootLift (a : F) :
    kpTransvectionLift σ hn hk a = kpCanonicalRootLift σ (ne_of_succ hk) a := by
  let s : Multiplicative F →* σ.Extension :=
    { toFun := fun b => kpTransvectionLift σ hn hk b.toAdd
      map_one' := kpTransvectionLift_zero hn hk
      map_mul' := fun b b' => kpTransvectionLift_add hn hk b.toAdd b'.toAdd }
  refine (kpCanonicalRootLift_eq_of_hom σ hn (ne_of_succ hk) s (fun b => ?_) a).symm
  exact (projection_kpTransvectionLift hn hk b).trans (Units.ext rfl)

/-- A lift of a diagonal matrix lies in the covered diagonal torus. -/
theorem mem_leviPreimage_of_projection_eq {x : σ.Extension} {t : Fin (m + 1) → Fˣ}
    (hx : projection σ x = diagonalUnits t) : x ∈ leviPreimage (singletons (m + 1)) σ :=
  ⟨singletonLevi F _, (Units.ext (by
    rw [BlockShape.leviEmbedding_singletonLevi_val, GeneralLinear.Iwasawa.diagonalUnits_val])).trans
    hx.symm⟩

/-- The middle factor `ũ(-s/d) ū̃(t) ũ(s) ū̃(-t/d)` of `ū̃(t) ũ(s)` for `d = 1 + t s`, where
`ũ` is the canonical lift of `1 + b E_{k k'}` and `ū̃(b) = g⁻¹ ũ(b) g`, defined for all `t, s` with
the field inverse of `d`. When `g` lies over the transposition of `k` and `k'` and `d ≠ 0`, it
lies over `diag(h_{k k'}(d⁻¹))` and in the covered diagonal torus
(`projection_kpSimpleCompositeTorus`, `kpSimpleCompositeTorus_mem`). -/
def kpSimpleCompositeTorus (g : σ.Extension) (t s : F) : σ.Extension :=
  kpTransvectionLift σ hn hk (-(s * (1 + t * s)⁻¹)) * (g⁻¹ * kpTransvectionLift σ hn hk t * g) *
    kpTransvectionLift σ hn hk s *
      (g⁻¹ * kpTransvectionLift σ hn hk (-(t * (1 + t * s)⁻¹)) * g)

/-- The factorization `ū̃(t) ũ(s) = ũ(s/d) t̃(t,s) ū̃(t/d)`, for all `t, s`, rearranging the
definition of the middle factor `t̃(t,s)`. -/
theorem kpSimpleComposite_bruhat (g : σ.Extension) (t s : F) :
    g⁻¹ * kpTransvectionLift σ hn hk t * g * kpTransvectionLift σ hn hk s =
      kpTransvectionLift σ hn hk (s * (1 + t * s)⁻¹) * kpSimpleCompositeTorus hn hk g t s *
        (g⁻¹ * kpTransvectionLift σ hn hk (t * (1 + t * s)⁻¹) * g) := by
  simp only [kpSimpleCompositeTorus, kpTransvectionLift_neg hn hk]
  group

theorem kpSimpleCompositeTorus_zero_left (g : σ.Extension) (s : F) :
    kpSimpleCompositeTorus hn hk g 0 s = 1 := by
  simp only [kpSimpleCompositeTorus, zero_mul, add_zero, inv_one, mul_one, neg_zero,
    kpTransvectionLift_zero hn hk, kpTransvectionLift_neg hn hk, mul_one, inv_mul_cancel]

variable {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))

include hg in
/-- `g⁻¹ ũ(c) g` is the canonical lift of `1 + c E_{k' k}`. -/
theorem inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift (c : F) :
    g⁻¹ * kpTransvectionLift σ hn hk c * g = kpCanonicalRootLift σ (ne_of_succ hk).symm c := by
  have h := kpCanonicalRootLift_conj σ g⁻¹ (ne_of_succ hk) (ne_of_succ hk).symm 1 (fun a => by
    rw [map_inv, inv_inv, hg, one_mul]
    have h' := permutation_simpleReflection_conj_transvectionUnit (F := F) (ne_of_succ hk) a
    exact Units.ext (congrArg Units.val h')) c
  rw [inv_inv, one_mul] at h
  rw [kpTransvectionLift_eq_kpCanonicalRootLift hn hk, h]

include hg in
/-- For units `t` and `d = 1 + t s`, the middle factor as a ratio of canonical coroot lifts. -/
theorem kpSimpleCompositeTorus_eq_kpCorootLift (t : Fˣ) (s : F) (d : Fˣ)
    (hd : (d : F) = 1 + t * s) :
    kpSimpleCompositeTorus hn hk g t s =
      kpCorootLift σ (ne_of_succ hk) (-t⁻¹) * (kpCorootLift σ (ne_of_succ hk) (-(d * t⁻¹)))⁻¹ := by
  have h := kpCanonicalRootLift_bruhat σ hn (ne_of_succ hk) t d s hd
  simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val] at h
  simp only [kpSimpleCompositeTorus]
  rw [inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift hn hk hg,
    inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift hn hk hg]
  simp only [kpTransvectionLift_eq_kpCanonicalRootLift hn hk, ← hd]
  exact h

include hg in
theorem projection_kpSimpleCompositeTorus (t s : F) (d : Fˣ) (hd : (d : F) = 1 + t * s) :
    projection σ (kpSimpleCompositeTorus hn hk g t s) = diagonalUnits (kpRootDiagonal k k' d⁻¹) := by
  by_cases ht : t = 0
  · subst ht
    have hd1 : d = 1 := Units.ext (by simpa using hd)
    subst hd1
    rw [kpSimpleCompositeTorus_zero_left, map_one, inv_one, map_one, map_one]
  · set t' : Fˣ := Units.mk0 t ht with ht'
    have htt : (t' : F) = t := rfl
    rw [← htt] at hd ⊢
    rw [kpSimpleCompositeTorus_eq_kpCorootLift hn hk hg t' s d hd, map_mul, map_inv,
      projection_kpCorootLift σ hn, projection_kpCorootLift σ hn, ← map_inv, ← map_mul, ← map_inv,
      ← map_mul]
    congr 2
    rw [inv_neg, neg_mul_neg]
    group

include hg in
theorem kpSimpleCompositeTorus_mem (t s : F) (hd : 1 + t * s ≠ 0) :
    kpSimpleCompositeTorus hn hk g t s ∈ leviPreimage (singletons (m + 1)) σ :=
  mem_leviPreimage_of_projection_eq
    (projection_kpSimpleCompositeTorus hn hk hg t s (Units.mk0 _ hd) rfl)

include hg in
/-- Conjugating the lower root lift by an element of the covered diagonal torus. -/
theorem inv_mul_lowerLift_mul {a : σ.Extension} {τ : Fin (m + 1) → Fˣ}
    (ha : projection σ a = diagonalUnits τ) (x : F) :
    a⁻¹ * (g⁻¹ * kpTransvectionLift σ hn hk x * g) * a =
      g⁻¹ * kpTransvectionLift σ hn hk ((τ k' : F)⁻¹ * (τ k : F) * x) * g := by
  set a' := g * a * g⁻¹ with ha'
  have hpa : projection σ a' = diagonalUnits (τ ∘ simpleReflection k k') := by
    rw [ha', map_mul, map_mul, map_inv, hg, ha]
    rw [← permutation_inv_conj_diagonalUnits, permutation_simpleReflection_inv]
  have h := inv_mul_kpTransvectionLift_mul hn hk hpa x
  have hsk : (τ ∘ simpleReflection k k') k = τ k' := by
    simp [simpleReflection, Equiv.swap_apply_left]
  have hsk' : (τ ∘ simpleReflection k k') k' = τ k := by
    simp [simpleReflection, Equiv.swap_apply_right]
  rw [hsk, hsk'] at h
  rw [← h, ha']
  group

include hg in
/-- Conjugating the middle factor by an element of the covered diagonal torus rescales the two
parameters by inverse factors. -/
theorem inv_mul_kpSimpleCompositeTorus_mul {a : σ.Extension} {τ : Fin (m + 1) → Fˣ}
    (ha : projection σ a = diagonalUnits τ) (t s : F) :
    a⁻¹ * kpSimpleCompositeTorus hn hk g t s * a =
      kpSimpleCompositeTorus hn hk g ((τ k' : F)⁻¹ * (τ k : F) * t)
        ((τ k : F)⁻¹ * (τ k' : F) * s) := by
  have hγ : (τ k : F)⁻¹ * (τ k' : F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _)
  have hd : 1 + (τ k' : F)⁻¹ * (τ k : F) * t * ((τ k : F)⁻¹ * (τ k' : F) * s) = 1 + t * s := by
    field_simp
  have hu (x : F) := inv_mul_kpTransvectionLift_mul hn hk ha x
  have hl (x : F) := inv_mul_lowerLift_mul hn hk hg ha x
  have e : a⁻¹ * kpSimpleCompositeTorus hn hk g t s * a =
      (a⁻¹ * kpTransvectionLift σ hn hk (-(s * (1 + t * s)⁻¹)) * a) *
        (a⁻¹ * (g⁻¹ * kpTransvectionLift σ hn hk t * g) * a) *
        (a⁻¹ * kpTransvectionLift σ hn hk s * a) *
        (a⁻¹ * (g⁻¹ * kpTransvectionLift σ hn hk (-(t * (1 + t * s)⁻¹)) * g) * a) := by
    simp only [kpSimpleCompositeTorus]
    group
  rw [e, hu, hu, hl, hl]
  simp only [kpSimpleCompositeTorus, hd]
  congr 4 <;> ring

/-! ### Centrality of the middle factor -/

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

include hk hσ in
/-- A lift of the root diagonal at `x` that commutes with the section at `diag(b)` in position
`k'` has `H(x, b) = 1`. -/
theorem symbol_eq_one_of_commute {x : σ.Extension} {y : Fˣ}
    (hx : projection σ x = diagonalUnits (kpRootDiagonal k k' y)) (b : Fˣ)
    (hc : x * sectionMap σ (diagonalUnits (Pi.mulSingle k' b)) =
      sectionMap σ (diagonalUnits (Pi.mulSingle k' b)) * x) :
    H y b = 1 := by
  have hcomm : Commute x.right (sectionMap σ (diagonalUnits (Pi.mulSingle k' b))).right := by
    change Commute (projection σ x) (projection σ (sectionMap σ _))
    rw [hx, projection_sectionMap]
    exact ((Commute.all _ _).map diagonalUnits)
  have h := σ.commutator_of_commute x (sectionMap σ (diagonalUnits (Pi.mulSingle k' b))) hcomm
  have h1 : ⁅x, sectionMap σ (diagonalUnits (Pi.mulSingle k' b))⁆ = 1 := by
    rw [commutatorElement_def, hc]
    group
  rw [h1] at h
  have hr : x.right = diagonalUnits (kpRootDiagonal k k' y) := hx
  have hs : (sectionMap σ (diagonalUnits (Pi.mulSingle k' b))).right =
      diagonalUnits (Pi.mulSingle k' b) := projection_sectionMap σ _
  rw [hr, hs, hσ, hσ, torusPairing_kpRootDiagonal_mulSingle H c (lt_of_succ hk),
    torusPairing_mulSingle_kpRootDiagonal H c (lt_of_succ hk), div_one] at h
  exact (NormalizedTwoCocycle.Extension.inl_injective σ (h.symm.trans (map_one _).symm))

include hk hg hσ in
/-- For a unit `d = 1 + t s`, if the middle factor commutes with the covered diagonal torus, `d`
is a symbol radical: `H(d, b) = 1` for every `b`. -/
theorem symbol_eq_one_of_kpSimpleCompositeTorus_mem_center (t s : F) (d : Fˣ)
    (hd : (d : F) = 1 + t * s)
    (hz : ∀ y ∈ leviPreimage (singletons (m + 1)) σ,
      kpSimpleCompositeTorus hn hk g t s * y = y * kpSimpleCompositeTorus hn hk g t s)
    (b : Fˣ) : H d b = 1 := by
  have h := symbol_eq_one_of_commute hk H c hσ
    (projection_kpSimpleCompositeTorus hn hk hg t s d hd) b
    (hz _ (mem_leviPreimage_of_projection_eq (projection_sectionMap σ _)))
  rwa [map_inv, MonoidHom.inv_apply, inv_eq_one] at h

include hA hσ in
private theorem cocycle_kpRootDiagonal_pow_left (y z : Fˣ) :
    σ (diagonalUnits (kpRootDiagonal k k' (y ^ n)), diagonalUnits (kpRootDiagonal k k' z)) = 1 := by
  rw [hσ, map_pow, map_pow, MonoidHom.pow_apply, hA]

include hg hA hσ in
/-- When `d = 1 + t s` is an `n`-th power `yⁿ` and the canonical coroot lift has the defect of
the cocycle section, the middle factor is the inverse of the section at `diag(h(y))ⁿ`. -/
theorem kpSimpleCompositeTorus_eq_inv_sectionMap
    (hD : KPCorootSectionDefect σ (ne_of_succ hk)) (t s : F) (y : Fˣ)
    (hd : (y : F) ^ n = 1 + t * s) :
    kpSimpleCompositeTorus hn hk g t s =
      (sectionMap σ (diagonalUnits (kpRootDiagonal k k' y ^ n)))⁻¹ := by
  rw [← kpCorootLift_pow_eq_sectionMap σ hn hD y]
  by_cases ht : t = 0
  · subst ht
    have hy : y ^ n = 1 := Units.ext (by simpa using hd)
    rw [kpSimpleCompositeTorus_zero_left, hy]
    have h1 := hD 1 1
    rw [mul_one, map_one, map_one] at h1
    have h2 : σ ((1 : GeneralLinear (m + 1) F), (1 : GeneralLinear (m + 1) F)) = 1 :=
      σ.normalized
    rw [h2, map_one, one_mul] at h1
    rw [mul_eq_right.mp h1, inv_one]
  · set t' : Fˣ := Units.mk0 t ht with ht'
    have htt : (t' : F) = t := rfl
    rw [← htt] at hd ⊢
    have hd' : ((y ^ n : Fˣ) : F) = 1 + t' * s := by rw [Units.val_pow_eq_pow_val, hd]
    rw [kpSimpleCompositeTorus_eq_kpCorootLift hn hk hg t' s (y ^ n) hd']
    have h := hD (y ^ n) (-t'⁻¹)
    rw [cocycle_kpRootDiagonal_pow_left H c hA hσ y (-t'⁻¹), map_one, one_mul] at h
    have e : y ^ n * -t'⁻¹ = -(y ^ n * t'⁻¹) := by rw [mul_neg]
    rw [e] at h
    rw [← h]
    group

end Cover

/-! ### The half modulus on a root diagonal -/

section HalfModulus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)}
  (hk : k.val + 1 = k'.val) {g : σ.Extension}
  (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))

include hk hg in
/-- The half modulus at a lift of the root diagonal `diag(x, x⁻¹)` in positions `k`, `k'` is
`|x|`. -/
theorem kpTorusHalfModulus_kpRootDiagonal (l : leviPreimage (singletons (m + 1)) σ) (x : Fˣ)
    (hl : projection σ l.val = diagonalUnits (kpRootDiagonal k k' x)) :
    (kpTorusHalfModulus σ D hn l : ℝ≥0) = BaseChange.residueAbsoluteNNReal F x := by
  have hkk := ne_of_succ hk
  have hδ := kpTorusHalfModulus_eq_mul (D := D) hn hg l _ hl
  let _ : Unique (GeneralLinear.InversionRoot (simpleReflection k k')) := simpleRootUnique hk
  rw [Fintype.prod_unique] at hδ
  change _ = _ * (((LocalFieldData.ofInstances F).normalizedAbsUnits (kpRootDiagonal k k' x k) /
      (LocalFieldData.ofInstances F).normalizedAbsUnits (kpRootDiagonal k k' x k') : ℝ≥0ˣ) :
        ℝ≥0) at hδ
  have hconj : projection σ ((torusPermutationConj σ hg l :
      leviPreimage (singletons (m + 1)) σ) : σ.Extension) = projection σ (l⁻¹).val := by
    rw [torusPermutationConj_apply_coe, map_mul, map_mul, map_inv, hg, hl,
      permutation_inv_conj_diagonalUnits]
    change _ = projection σ (l.val)⁻¹
    rw [map_inv, hl, ← map_inv]
    congr 1
    funext i
    simp only [Function.comp_apply, simpleReflection, Pi.inv_apply, kpRootDiagonal_apply hkk]
    rcases eq_or_ne i k with rfl | hik
    · simp [Equiv.swap_apply_left, hkk.symm]
    · rcases eq_or_ne i k' with rfl | hik'
      · simp [Equiv.swap_apply_right, hik]
      · simp [Equiv.swap_apply_of_ne_of_ne hik hik', hik, hik']
  rw [kpTorusHalfModulus_eq_of_projection_eq hn hconj, map_inv] at hδ
  have hxk : kpRootDiagonal k k' x k = x := by simp [kpRootDiagonal_apply hkk]
  have hxk' : kpRootDiagonal k k' x k' = x⁻¹ := by simp [kpRootDiagonal_apply hkk, hkk.symm]
  rw [hxk, hxk', Units.val_div_eq_div_val, normalizedAbsUnits_val, normalizedAbsUnits_val] at hδ
  set δ := (kpTorusHalfModulus σ D hn l : ℝ≥0) with hδdef
  have hδ0 : δ ≠ 0 := Units.ne_zero _
  set a := BaseChange.residueAbsoluteNNReal F (x : F) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact (map_ne_zero _).mpr (Units.ne_zero x)
  have hai : BaseChange.residueAbsoluteNNReal F ((x⁻¹ : Fˣ) : F) = a⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  rw [hai, Units.val_inv_eq_inv_val, ← hδdef] at hδ
  have hsq : δ ^ 2 = a ^ 2 := by
    have h2 : δ * δ = a / a⁻¹ := by
      calc δ * δ = δ⁻¹ * (a / a⁻¹) * δ := by rw [← hδ]
        _ = a / a⁻¹ := by field_simp
    rw [sq, sq, h2, div_inv_eq_mul]
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hsq

end HalfModulus

/-! ### The multipliers of the two operators -/

section Multiplier

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val) {g : σ.Extension}
  (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "‖" x "‖ₐ" => LocalField.residueNormalizedAbsoluteValue F x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The central element `z_y = g⁻¹ t g t⁻¹` is the power section at the coroot value `h(y)` with
`y` in position `k'` and `y⁻¹` in position `k`. -/
theorem kpSimpleCenter_eq_kpTorusPowerSection (y : Fˣ) :
    kpSimpleCenter hg H c hA hσ y =
      kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal k' k y) := by
  have hw := DFunLike.congr_fun (kpTorusPowerSection_weyl σ H c n hA hσ hg)
    (Pi.mulSingle k y : Fin (m + 1) → Fˣ)
  have hp : kpDiagonalWeylPullback (simpleReflection k k')
      (Pi.mulSingle k y : Fin (m + 1) → Fˣ) = Pi.mulSingle k' y := by
    funext i
    rw [kpDiagonalWeylPullback_apply]
    simp only [Pi.mulSingle_apply, simpleReflection, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hp] at hw
  unfold kpSimpleCenter
  rw [show (Subgroup.centerCongr (torusPermutationConj σ hg))
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k y)) =
      (Subgroup.centerCongr (torusPermutationConj σ hg)).toMonoidHom
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k y)) from rfl, hw, ← map_inv, ← map_mul]
  exact congrArg _ (funext fun l => (kpRootDiagonal_apply_eq k' k y l).symm)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

include hk in
/-- The multiplier of the regularized operator of a simple reflection:
`κ(y) = |y|⁻ⁿ χ_α(y)⁻¹`, where `χ_α` is the root power character of the central character at
the simple root `(k, k')`. -/
theorem simpleMultiplier_eq (y : Fˣ) :
    P.simpleMultiplier hn hg H c hA hσ y =
      (((‖(y : F)‖ₐ ^ n : ℝ) : ℂ))⁻¹ *
        ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' y : ℂˣ) : ℂ)⁻¹ := by
  have hl : projection σ (((P.simpleCenterElement hg H c hA hσ y : P.subgroup) :
      leviPreimage (singletons (m + 1)) σ) : σ.Extension) =
        diagonalUnits (kpRootDiagonal k k' (y ^ n)⁻¹) := by
    change projection σ (((kpSimpleCenter hg H c hA hσ y :
      Subgroup.center (leviPreimage (singletons (m + 1)) σ)) :
        leviPreimage (singletons (m + 1)) σ) : σ.Extension) = _
    rw [kpSimpleCenter_eq_kpTorusPowerSection hg H c hA hσ y]
    change projection σ (sectionMap σ (diagonalUnits (kpRootDiagonal k' k y ^ n))) = _
    rw [projection_sectionMap]
    congr 1
    rw [← map_pow, kpRootDiagonal_swap k k', MonoidHom.inv_apply, map_inv]
  have hδ := kpTorusHalfModulus_kpRootDiagonal (D := D) hn hk hg _ _ hl
  have hχ : (P.character (P.simpleCenterElement hg H c hA hσ y) : ℂˣ) =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' y)⁻¹ := by
    change P.centralCharacter (kpSimpleCenter hg H c hA hσ y) = _
    rw [kpSimpleCenter_eq_kpTorusPowerSection hg H c hA hσ y, ← MonoidHom.inv_apply,
      ← kpRootPowerCharacter_swap]
    rfl
  unfold simpleMultiplier
  rw [hδ, hχ, Units.val_inv_eq_inv_val]
  congr 1
  have habs : ((BaseChange.residueAbsoluteNNReal F ((y ^ n : Fˣ) : F)⁻¹ : ℝ≥0) : ℝ) =
      ‖((y ^ n : Fˣ) : F)⁻¹‖ₐ := rfl
  rw [habs, map_inv₀, Units.val_pow_eq_pow_val, map_pow, Complex.ofReal_inv]
  exact Units.val_inv_eq_inv_val _

include hk in
/-- The multiplier of the regularized operator of the Weyl twist, for the inverse lift `g⁻¹`:
`κ'(y) = |y|⁻ⁿ χ_α(y)`. -/
theorem weylTwist_simpleMultiplier_eq (y : Fˣ) :
    (P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ y =
      (((‖(y : F)‖ₐ ^ n : ℝ) : ℂ))⁻¹ *
        ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' y : ℂˣ) : ℂ) := by
  rw [simpleMultiplier_eq hn hk (projection_inv_of_simpleReflection hg) H c hA hσ,
    centralCharacter_weylTwist, kpRootPowerCharacter_weylTwist σ H c n hA hσ hg]
  have h1 : (simpleReflection k k').symm k = k' := by
    simp [simpleReflection, Equiv.swap_apply_left]
  have h2 : (simpleReflection k k').symm k' = k := by
    simp [simpleReflection, Equiv.swap_apply_right]
  rw [h1, h2, kpRootPowerCharacter_swap, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]

end KPPrincipalSeriesCharacter

end Multiplier

end Langlands.KazhdanPatterson
