import Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.Covering.KazhdanPatterson.WeylMatrices

/-! # The torus factor of the rank-one Bruhat decomposition in the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (BlockShape permutation simpleReflection)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (transvectionUnit lt_of_succ ne_of_succ)
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Matrix identities -/

section Matrices

variable {F : Type u} [Field F] {m : ℕ}

theorem permutation_simpleReflection_inv (k k' : Fin (m + 1)) :
    (permutation (m + 1) F (simpleReflection k k'))⁻¹ =
      permutation (m + 1) F (simpleReflection k k') := by
  rw [GeneralLinear.permutation_inv, simpleReflection, Equiv.swap_inv]

theorem permutation_simpleReflection_mul_self (k k' : Fin (m + 1)) :
    permutation (m + 1) F (simpleReflection k k') * permutation (m + 1) F (simpleReflection k k') =
      1 := by
  rw [← map_mul, simpleReflection, Equiv.swap_mul_self, map_one]

/-- Conjugating `1 + b E_{k k'}` by the permutation matrix of the transposition of `k` and `k'`
gives `1 + b E_{k' k}`. -/
theorem permutation_simpleReflection_conj_transvectionUnit {k k' : Fin (m + 1)} (h : k ≠ k')
    (b : F) :
    (permutation (m + 1) F (simpleReflection k k'))⁻¹ * transvectionUnit k k' h b *
      permutation (m + 1) F (simpleReflection k k') = transvectionUnit k' k h.symm b := by
  apply Units.ext
  ext i j
  rw [GeneralLinear.permutation_inv_conj_entry]
  change Matrix.transvection k k' b (Equiv.swap k k' i) (Equiv.swap k k' j) =
    Matrix.transvection k' k b i j
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    (Equiv.swap k k').injective.eq_iff]
  congr 1
  have h₁ : (k = Equiv.swap k k' i) ↔ (k' = i) := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  have h₂ : (k' = Equiv.swap k k' j) ↔ (k = j) := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
  simp only [h₁, h₂]

/-- The rank-one Bruhat identity in the linear group: for a unit `c` and the transposition `w` of
`k` and `k'`, the product `u(-c⁻¹) w⁻¹ u(c) w⁻¹ u(-c⁻¹) w` is the diagonal matrix with entries
`-c⁻¹` at `k` and `c` at `k'`, where `u(b) = 1 + b E_{k k'}`. -/
theorem transvectionUnit_bruhat_diagonalUnits {k k' : Fin (m + 1)} (h : k ≠ k') (c : Fˣ) :
    transvectionUnit k k' h (-(c : F)⁻¹) * (permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        transvectionUnit k k' h (c : F) *
        ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
          transvectionUnit k k' h (-(c : F)⁻¹) * permutation (m + 1) F (simpleReflection k k')) =
      diagonalUnits (fun i => if i = k then -c⁻¹ else if i = k' then c else 1) := by
  set W := permutation (m + 1) F (simpleReflection k k') with hW
  have hWi : W⁻¹ = W := permutation_simpleReflection_inv k k'
  have hWW : W * W = 1 := permutation_simpleReflection_mul_self k k'
  have h₁ : W⁻¹ * transvectionUnit k k' h (c : F) = transvectionUnit k' k h.symm (c : F) * W⁻¹ := by
    rw [← permutation_simpleReflection_conj_transvectionUnit h, ← hW]
    group
  let d₀ : Fin (m + 1) → Fˣ := fun j => if j = k then -(-c⁻¹)⁻¹ else if j = k' then -c⁻¹ else 1
  have hweyl : transvectionUnit k k' h (-(c : F)⁻¹) * transvectionUnit k' k h.symm (c : F) *
      transvectionUnit k k' h (-(c : F)⁻¹) = W * diagonalUnits d₀ := by
    have hx := toGL_rootWeylMatrix k k' h (-c⁻¹)
    have e₁ : (((-c⁻¹ : Fˣ)) : F) = -(c : F)⁻¹ := by simp
    have e₂ : -(((((-c⁻¹ : Fˣ))⁻¹ : Fˣ)) : F) = c := by simp
    have hl : toGL (rootWeylMatrix k k' h (-c⁻¹)) =
        transvectionUnit k k' h (((-c⁻¹ : Fˣ)) : F) *
          (transvectionUnit k' k h.symm (-(((((-c⁻¹ : Fˣ))⁻¹ : Fˣ)) : F)) *
            transvectionUnit k k' h (((-c⁻¹ : Fˣ)) : F)) :=
      Units.ext rfl
    rw [hl, e₁, e₂] at hx
    rw [mul_assoc, hx]
    rfl
  calc
    _ = transvectionUnit k k' h (-(c : F)⁻¹) * (W⁻¹ * transvectionUnit k k' h (c : F)) * W⁻¹ *
          transvectionUnit k k' h (-(c : F)⁻¹) * W := by group
    _ = transvectionUnit k k' h (-(c : F)⁻¹) * transvectionUnit k' k h.symm (c : F) * (W⁻¹ * W⁻¹) *
          transvectionUnit k k' h (-(c : F)⁻¹) * W := by rw [h₁]; group
    _ = (transvectionUnit k k' h (-(c : F)⁻¹) * transvectionUnit k' k h.symm (c : F) *
          transvectionUnit k k' h (-(c : F)⁻¹)) * W := by rw [hWi, hWW]; group
    _ = W⁻¹ * diagonalUnits d₀ * W := by rw [hweyl, hWi]
    _ = diagonalUnits (d₀ ∘ simpleReflection k k') := permutation_inv_conj_diagonalUnits _ d₀
    _ = _ := by
      congr 1
      funext i
      simp only [Function.comp_apply, simpleReflection, d₀]
      rcases eq_or_ne i k with rfl | hik
      · simp [Equiv.swap_apply_left, h.symm]
      · rcases eq_or_ne i k' with rfl | hik'
        · simp [Equiv.swap_apply_right, hik]
        · simp [Equiv.swap_apply_of_ne_of_ne hik hik', hik, hik']

end Matrices

/-! ### Root lifts and the middle factor -/

section Cover

variable {F : Type u} [Field F] {m n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

theorem kpTransvectionLift_add (a b : F) :
    kpTransvectionLift σ hn hk (a + b) =
      kpTransvectionLift σ hn hk a * kpTransvectionLift σ hn hk b := by
  rw [kpTransvectionLift, kpTransvectionLift, kpTransvectionLift, ← map_mul]
  congr 1
  apply Subtype.ext
  exact (GeneralLinear.PositiveSpherical.transvectionUnit_mul k k' (ne_of_succ hk) a b).symm

theorem kpTransvectionLift_zero : kpTransvectionLift σ hn hk 0 = 1 := by
  have h := kpTransvectionLift_add (σ := σ) hn hk 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

theorem kpTransvectionLift_neg (a : F) :
    kpTransvectionLift σ hn hk (-a) = (kpTransvectionLift σ hn hk a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← kpTransvectionLift_add, neg_add_cancel, kpTransvectionLift_zero]

/-- The middle factor `ũ(-s⁻¹) g⁻¹ ũ(s) ū̃(-s⁻¹)` of `g⁻¹ ũ(s)`, where `ũ` is the canonical
lift of `u(b) = 1 + b E_{k k'}` and `ū̃(b) = g⁻¹ ũ(b) g`, defined for every `s` with the field
inverse. When `g` lies over the transposition of `k` and `k'` and `s ≠ 0`, it lies in the covered
diagonal torus (`kpSimpleBruhatTorus_mem`); at `s = 0` it equals `g⁻¹`
(`kpSimpleBruhatTorus_zero`). -/
def kpSimpleBruhatTorus (g : σ.Extension) (s : F) : σ.Extension :=
  kpTransvectionLift σ hn hk (-s⁻¹) * g⁻¹ * kpTransvectionLift σ hn hk s *
    (g⁻¹ * kpTransvectionLift σ hn hk (-s⁻¹) * g)

/-- The factorization `g⁻¹ ũ(s) = ũ(s⁻¹) t(s) ū̃(s⁻¹)`, for every `s`, rearranging the
definition of the middle factor `t(s)`. -/
theorem kpSimpleBruhat_eq (g : σ.Extension) (s : F) :
    g⁻¹ * kpTransvectionLift σ hn hk s =
      kpTransvectionLift σ hn hk s⁻¹ * kpSimpleBruhatTorus hn hk g s *
        (g⁻¹ * kpTransvectionLift σ hn hk s⁻¹ * g) := by
  simp only [kpSimpleBruhatTorus, kpTransvectionLift_neg hn hk]
  group

/-- At `s = 0` the middle factor is `g⁻¹`, since the field inverse of `0` is `0`. -/
theorem kpSimpleBruhatTorus_zero (g : σ.Extension) : kpSimpleBruhatTorus hn hk g 0 = g⁻¹ := by
  simp only [kpSimpleBruhatTorus, inv_zero, neg_zero, kpTransvectionLift_zero hn hk, one_mul,
    mul_one, inv_mul_cancel]

variable {g : σ.Extension}
  (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))

include hg in
theorem projection_kpSimpleBruhatTorus (s : Fˣ) :
    projection σ (kpSimpleBruhatTorus hn hk g s) =
      diagonalUnits (fun i => if i = k then -s⁻¹ else if i = k' then s else 1) := by
  simp only [kpSimpleBruhatTorus, map_mul, map_inv, hg, projection_kpTransvectionLift]
  exact transvectionUnit_bruhat_diagonalUnits (ne_of_succ hk) s

include hg in
theorem kpSimpleBruhatTorus_mem (s : Fˣ) :
    kpSimpleBruhatTorus hn hk g s ∈ leviPreimage (singletons (m + 1)) σ :=
  ⟨singletonLevi F _, (Units.ext (by
    rw [BlockShape.leviEmbedding_singletonLevi_val, GeneralLinear.Iwasawa.diagonalUnits_val])).trans
    (projection_kpSimpleBruhatTorus hn hk hg s).symm⟩

include hg in
/-- The square of a lift of a transposition is central. -/
theorem mul_self_mem_center : g * g ∈ Subgroup.center σ.Extension :=
  σ.ker_projection_le_center (by
    rw [MonoidHom.mem_ker, map_mul, hg, permutation_simpleReflection_mul_self])

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The central element `g⁻¹ t g t⁻¹` of the covered torus, for the section `t` at
`diag(yⁿ)` in position `k`. It lies over the diagonal matrix with entries `y⁻ⁿ` at `k` and `yⁿ`
at `k'`. -/
def kpSimpleCenter (y : Fˣ) : Subgroup.center (leviPreimage (singletons (m + 1)) σ) :=
  Subgroup.centerCongr (torusPermutationConj σ hg)
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k y : Fin (m + 1) → Fˣ)) *
    (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k y : Fin (m + 1) → Fˣ))⁻¹

theorem kpSimpleCenter_coe (y : Fˣ) :
    (((kpSimpleCenter hg H c hA hσ y : leviPreimage (singletons (m + 1)) σ)) : σ.Extension) =
      g⁻¹ * sectionMap σ (diagonalUnits ((Pi.mulSingle k y : Fin (m + 1) → Fˣ) ^ n)) * g *
        (sectionMap σ (diagonalUnits ((Pi.mulSingle k y : Fin (m + 1) → Fˣ) ^ n)))⁻¹ :=
  rfl

include hk in
/-- Homogeneity of the middle factor: `t(yⁿ s) = z_y t(s)` for units `y` and `s` and the central
element `z_y`. -/
theorem kpSimpleBruhatTorus_pow_mul (y s : Fˣ) :
    kpSimpleBruhatTorus hn hk g ((y : F) ^ n * s) =
      ((kpSimpleCenter hg H c hA hσ y : leviPreimage (singletons (m + 1)) σ) : σ.Extension) *
        kpSimpleBruhatTorus hn hk g s := by
  have hkk : k ≠ k' := ne_of_succ hk
  set T := (Pi.mulSingle k y : Fin (m + 1) → Fˣ) ^ n with hT_def
  set t := sectionMap σ (diagonalUnits T) with ht_def
  set t' := g⁻¹ * t * g with ht'_def
  set u := kpTransvectionLift σ hn hk with hu
  set a : F := (y : F) ^ n with ha_def
  have ha : a ≠ 0 := pow_ne_zero _ y.ne_zero
  have hs : (s : F) ≠ 0 := s.ne_zero
  have hpt : projection σ t = diagonalUnits T := projection_sectionMap σ _
  have hpt' : projection σ t' = diagonalUnits (T ∘ simpleReflection k k') := by
    rw [ht'_def, map_mul, map_mul, map_inv, hg, hpt, permutation_inv_conj_diagonalUnits]
  have hpti : projection σ t⁻¹ = diagonalUnits T⁻¹ := by rw [map_inv, hpt, map_inv]
  have hTk : T k = y ^ n := by simp [hT_def]
  have hTk' : T k' = 1 := by simp [hT_def, hkk.symm]
  have F₁ (β : F) : t * u β * t⁻¹ = u (a * β) := by
    have h := inv_mul_kpTransvectionLift_mul hn hk hpti β
    rw [inv_inv] at h
    rw [hu, h]
    congr 1
    simp [hTk, hTk', ha_def]
  have F₂ (β : F) : t'⁻¹ * u β * t' = u (a * β) := by
    rw [hu, inv_mul_kpTransvectionLift_mul hn hk hpt' β]
    congr 1
    simp [simpleReflection, hTk, hTk', ha_def]
  have hgg : ∀ z : σ.Extension, z * (g * g) = (g * g) * z :=
    fun z => Subgroup.mem_center_iff.mp (mul_self_mem_center hg) z
  have e₁ : t' * u (-(s : F)⁻¹) = u (-(a * s)⁻¹) * t' := by
    have h := F₂ (-(a * s)⁻¹)
    have h' : a * -(a * (s : F))⁻¹ = -(s : F)⁻¹ := by field_simp
    rw [h'] at h
    rw [← h]
    group
  have e₂ : t' * g⁻¹ = g⁻¹ * t := by rw [ht'_def]; group
  have e₃ : t * u s = u (a * s) * t := by rw [← F₁ s]; group
  have e₄ : t * g⁻¹ = g⁻¹ * t' := by
    calc t * g⁻¹ = g⁻¹ * g⁻¹ * (g * g * t) * g⁻¹ := by group
      _ = g⁻¹ * g⁻¹ * (t * (g * g)) * g⁻¹ := by rw [hgg t]
      _ = g⁻¹ * t' := by rw [ht'_def]; group
  have e₅ : t' * g * t⁻¹ = g := by
    calc t' * g * t⁻¹ = g⁻¹ * (t * (g * g)) * t⁻¹ := by rw [ht'_def]; group
      _ = g⁻¹ * (g * g * t) * t⁻¹ := by rw [hgg t]
      _ = g := by group
  have hmain : t' * kpSimpleBruhatTorus hn hk g s * t⁻¹ =
      kpSimpleBruhatTorus hn hk g (a * s) := by
    simp only [kpSimpleBruhatTorus, ← hu]
    calc t' * (u (-(s : F)⁻¹) * g⁻¹ * u s * (g⁻¹ * u (-(s : F)⁻¹) * g)) * t⁻¹
        = (t' * u (-(s : F)⁻¹)) * g⁻¹ * u s * g⁻¹ * u (-(s : F)⁻¹) * g * t⁻¹ := by group
      _ = u (-(a * s)⁻¹) * (t' * g⁻¹) * u s * g⁻¹ * u (-(s : F)⁻¹) * g * t⁻¹ := by
          rw [e₁]; group
      _ = u (-(a * s)⁻¹) * g⁻¹ * (t * u s) * g⁻¹ * u (-(s : F)⁻¹) * g * t⁻¹ := by
          rw [e₂]; group
      _ = u (-(a * s)⁻¹) * g⁻¹ * u (a * s) * (t * g⁻¹) * u (-(s : F)⁻¹) * g * t⁻¹ := by
          rw [e₃]; group
      _ = u (-(a * s)⁻¹) * g⁻¹ * u (a * s) * g⁻¹ * (t' * u (-(s : F)⁻¹)) * g * t⁻¹ := by
          rw [e₄]; group
      _ = u (-(a * s)⁻¹) * g⁻¹ * u (a * s) * g⁻¹ * u (-(a * s)⁻¹) * (t' * g * t⁻¹) := by
          rw [e₁]; group
      _ = u (-(a * s)⁻¹) * g⁻¹ * u (a * s) * (g⁻¹ * u (-(a * s)⁻¹) * g) := by
          rw [e₅]; group
  have hcomm : kpSimpleBruhatTorus hn hk g s * t⁻¹ = t⁻¹ * kpSimpleBruhatTorus hn hk g s := by
    have hc := Subgroup.mem_center_iff.mp
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k y : Fin (m + 1) → Fˣ)).property
      ⟨_, kpSimpleBruhatTorus_mem hn hk hg s⟩
    have hc' : kpSimpleBruhatTorus hn hk g s * t = t * kpSimpleBruhatTorus hn hk g s :=
      congrArg Subtype.val hc
    calc kpSimpleBruhatTorus hn hk g s * t⁻¹
        = t⁻¹ * (t * kpSimpleBruhatTorus hn hk g s) * t⁻¹ := by group
      _ = t⁻¹ * (kpSimpleBruhatTorus hn hk g s * t) * t⁻¹ := by rw [hc']
      _ = t⁻¹ * kpSimpleBruhatTorus hn hk g s := by group
  have hz : ((kpSimpleCenter hg H c hA hσ y : leviPreimage (singletons (m + 1)) σ) :
      σ.Extension) = t' * t⁻¹ := by
    rw [ht'_def]
    exact kpSimpleCenter_coe hg H c hA hσ y
  rw [← hmain, hz, mul_assoc t', hcomm]
  group

end Cover

end Langlands.KazhdanPatterson
