import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.LocallyUnipotentRoot
import Mathlib.LinearAlgebra.Matrix.CharP

/-! # Conjugating canonical unipotent lifts in covers of `GL_r` -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (upperUnipotent)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe u v

section Roots

variable {F : Type u} [Field F] {r : ℕ}

/-- A matrix whose entries vanish on and below the diagonal has vanishing `r`-th power. -/
theorem pow_eq_zero_of_strictUpper (N : Matrix (Fin r) (Fin r) F)
    (hN : ∀ i j : Fin r, j ≤ i → N i j = 0) : N ^ r = 0 := by
  have key : ∀ k : ℕ, ∀ i j : Fin r, j.val < i.val + k → (N ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      rw [pow_zero, Matrix.one_apply_ne]
      intro h
      subst h
      omega
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : c.val < i.val + k
      · rw [ih i c hc, zero_mul]
      · rw [hN c j (Fin.le_def.mpr (by omega)), mul_zero]
  ext i j
  have := j.isLt
  rw [key r i j (by omega), Matrix.zero_apply]

/-- A matrix `g` of `GL_r` is unipotent: `(g - 1) ^ r = 0`. -/
def IsGLUnipotent (g : GeneralLinear r F) : Prop :=
  ((g : Matrix (Fin r) (Fin r) F) - 1) ^ r = 0

theorem isGLUnipotent_of_mem_upperUnipotent {g : GeneralLinear r F}
    (hg : g ∈ upperUnipotent r F) : IsGLUnipotent g := by
  apply pow_eq_zero_of_strictUpper
  intro i j hji
  rcases hji.lt_or_eq with hlt | rfl
  · rw [Matrix.sub_apply, hg.1 hlt, Matrix.one_apply_ne hlt.ne', sub_zero]
  · rw [Matrix.sub_apply, hg.2 j, Matrix.one_apply_eq, sub_self]

theorem IsGLUnipotent.conj {g : GeneralLinear r F} (hg : IsGLUnipotent g)
    (x : GeneralLinear r F) : IsGLUnipotent (x * g * x⁻¹) := by
  unfold IsGLUnipotent at hg ⊢
  have e : ((x * g * x⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) - 1 =
      (x : Matrix (Fin r) (Fin r) F) * ((g : Matrix (Fin r) (Fin r) F) - 1) *
        ((x⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e, Units.conj_pow, hg, mul_zero, zero_mul]

/-- Uniqueness of unipotent roots in `GL_r`: two unipotent matrices with the same `e`-th power
agree when `e` is invertible in `F`. In characteristic zero this is the uniqueness of
binomial-series roots; in characteristic `p ∤ e` a unipotent matrix has `p`-power order. -/
theorem eq_of_pow_eq_of_isGLUnipotent {e : ℕ} (he : (e : F) ≠ 0) {a b : GeneralLinear r F}
    (ha : IsGLUnipotent a) (hb : IsGLUnipotent b) (hab : a ^ e = b ^ e) : a = b := by
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he Nat.cast_zero
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    apply Units.ext
    exact Subsingleton.elim _ _
  obtain ⟨p, hchar⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hp | hp
  · have := Fact.mk hp
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hord : ∀ c : GeneralLinear r F, IsGLUnipotent c → c ^ (p ^ r) = 1 := by
      intro c hc
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      have h1 : (c : Matrix (Fin r) (Fin r) F) = 1 + ((c : Matrix (Fin r) (Fin r) F) - 1) := by
        abel
      rw [h1, add_pow_char_pow_of_commute p r (Commute.one_left _), one_pow]
      have hle : r ≤ p ^ r := (Nat.lt_pow_self hp.one_lt).le
      rw [← Nat.sub_add_cancel hle, pow_add, hc, mul_zero, add_zero]
    have hcop : Nat.Coprime e (p ^ r) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      exact he ((CharP.cast_eq_zero_iff F p e).mpr hdvd)
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop
      (Nat.one_lt_pow (by omega) hp.one_lt)
    have hroot : ∀ c : GeneralLinear r F, IsGLUnipotent c → c = (c ^ e) ^ m := by
      intro c hc
      rw [← pow_mul, pow_eq_pow_mod (e * m) (hord c hc), hm, pow_one]
    rw [hroot a ha, hroot b hb, hab]
  · subst hp
    have : CharZero F := CharP.charP_to_charZero F
    let φ := Matrix.toLinAlgEquiv' (R := F) (n := Fin r)
    have hunip : ∀ c : GeneralLinear r F, IsGLUnipotent c →
        IsLocallyUnipotent (φ (c : Matrix (Fin r) (Fin r) F)) := by
      intro c hc v
      refine ⟨r, ?_⟩
      have h0 : (φ (c : Matrix (Fin r) (Fin r) F) - 1) ^ r = 0 := by
        rw [← map_one φ, ← map_sub, ← map_pow, hc, map_zero]
      rw [h0, LinearMap.zero_apply]
    have hpow : ∀ c : GeneralLinear r F,
        φ ((c ^ e : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
          φ (c : Matrix (Fin r) (Fin r) F) ^ e := by
      intro c
      rw [Units.val_pow_eq_pow_val, map_pow]
    have hT := (hunip a ha).pow e
    have h1 := eq_unipotentRoot he0 hT (hunip a ha) rfl
    have h2 := eq_unipotentRoot he0 hT (hunip b hb) (by rw [← hpow, ← hpow, hab])
    apply Units.ext
    exact φ.injective (h1.trans h2.symm)

end Roots

section Splitting

variable {F : Type u} [Field F] {r : ℕ} {W : Type v} [Group W] {e : ℕ} (hF : (e : F) ≠ 0)

/-- The upper unipotent matrices that conjugation by `g` keeps upper unipotent. -/
def upperUnipotentConj (g : GeneralLinear r F) : Subgroup (GeneralLinear r F) :=
  upperUnipotent r F ⊓ (upperUnipotent r F).comap (MulAut.conj g).toMonoidHom

theorem mem_upperUnipotentConj {g h : GeneralLinear r F} :
    h ∈ upperUnipotentConj g ↔ h ∈ upperUnipotent r F ∧ g * h * g⁻¹ ∈ upperUnipotent r F :=
  Iff.rfl

include hF in
/-- The `e`-th power map is bijective on `upperUnipotentConj g`. -/
theorem upperUnipotentConj_pow_bijective (g : GeneralLinear r F) :
    Function.Bijective (fun a : upperUnipotentConj g => a ^ e) := by
  constructor
  · intro a b hab
    have h1 : (a ^ e).val = (b ^ e).val := congrArg Subtype.val hab
    simp only [SubgroupClass.coe_pow] at h1
    have h2 := GeneralLinear.upperUnipotent_pow_injective e hF
      (a₁ := ⟨a.val, a.2.1⟩) (a₂ := ⟨b.val, b.2.1⟩) (Subtype.ext (by simpa using h1))
    have h3 : (a : GeneralLinear r F) = b :=
      congrArg (fun z : upperUnipotent r F => (z : GeneralLinear r F)) h2
    exact Subtype.ext h3
  · intro b
    let b' : upperUnipotent r F := ⟨b.val, b.2.1⟩
    let a₀ := GeneralLinear.upperUnipotentPowerRoot e b'
    have ha₀ : a₀.val ^ e = b.val :=
      congrArg Subtype.val (GeneralLinear.upperUnipotentPowerRoot_pow e hF b')
    let v : upperUnipotent r F := ⟨g * b.val * g⁻¹, b.2.2⟩
    let v₀ := GeneralLinear.upperUnipotentPowerRoot e v
    have hv₀ : v₀.val ^ e = g * b.val * g⁻¹ :=
      congrArg Subtype.val (GeneralLinear.upperUnipotentPowerRoot_pow e hF v)
    have hconj : g * a₀.val * g⁻¹ = v₀.val := by
      apply eq_of_pow_eq_of_isGLUnipotent hF
        ((isGLUnipotent_of_mem_upperUnipotent a₀.2).conj g)
        (isGLUnipotent_of_mem_upperUnipotent v₀.2)
      rw [conj_pow, ha₀, hv₀]
    refine ⟨⟨a₀.val, a₀.2, ?_⟩, ?_⟩
    · change g * a₀.val * g⁻¹ ∈ upperUnipotent r F
      rw [hconj]
      exact v₀.2
    · apply Subtype.ext
      simp only [SubgroupClass.coe_pow]
      exact ha₀

variable {q : W →* GeneralLinear r F} (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- Conjugation is compatible with the canonical splitting of the upper unipotent group: for
`x` in the cover and `u` upper unipotent with `q(x) u q(x)⁻¹` upper unipotent,
`x s(u) x⁻¹ = s(q(x) u q(x)⁻¹)`. -/
theorem conj_glUpperUnipotentSplitting (x : W) (u : upperUnipotent r F)
    (hu : q x * u.val * (q x)⁻¹ ∈ upperUnipotent r F) :
    x * (glUpperUnipotentSplitting e hF q hq hc hk).default.val u * x⁻¹ =
      (glUpperUnipotentSplitting e hF q hq hc hk).default.val ⟨_, hu⟩ := by
  let g := q x
  let H := upperUnipotentConj g
  let S := (glUpperUnipotentSplitting e hF q hq hc hk).default
  have : Group.IsNilpotent (upperUnipotent r F) := GeneralLinear.upperUnipotent_isNilpotent r F
  have hHN : H ≤ upperUnipotent r F := inf_le_left
  have : Group.IsNilpotent H :=
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hHN)).mp inferInstance
  let U := subgroupPowerSplitting H e q hq (upperUnipotentConj_pow_bijective hF g) hc hk
  let φ : H →* upperUnipotent r F :=
    ((MulAut.conj g).toMonoidHom.comp H.subtype).codRestrict _ (fun h => h.2.2)
  let s1 : {s : H →* W // ∀ a, q (s a) = a.val} :=
    ⟨S.val.comp (Subgroup.inclusion hHN), fun a => S.property _⟩
  let s2 : {s : H →* W // ∀ a, q (s a) = a.val} :=
    ⟨(MulAut.conj x⁻¹).toMonoidHom.comp (S.val.comp φ), fun a => by
      change q (x⁻¹ * S.val (φ a) * x⁻¹⁻¹) = a.val
      simp only [map_mul, map_inv, inv_inv]
      rw [S.property]
      change g⁻¹ * (g * a.val * g⁻¹) * g = a.val
      group⟩
  have h12 : s1 = s2 := (U.uniq s1).trans (U.uniq s2).symm
  have h3 := congrArg (fun s : {s : H →* W // ∀ a, q (s a) = a.val} =>
    s.val ⟨u.val, u.2, hu⟩) h12
  change S.val ⟨u.val, u.2⟩ = x⁻¹ * S.val ⟨g * u.val * g⁻¹, hu⟩ * x⁻¹⁻¹ at h3
  change x * S.val u * x⁻¹ = S.val ⟨g * u.val * g⁻¹, hu⟩
  rw [show (⟨u.val, u.2⟩ : upperUnipotent r F) = u from rfl] at h3
  rw [h3]
  group

/-- The canonical splitting over a standard block radical is the restriction of the
canonical splitting over the upper unipotent group. -/
theorem blockUnipotentSplitting_apply (B : GeneralLinear.BlockShape r)
    (u : B.unipotentSubgroup F) :
    (blockUnipotentSplitting B e hF q hq hc hk).default.val u =
      (glUpperUnipotentSplitting e hF q hq hc hk).default.val
        ⟨u.val, B.unipotentSubgroup_le_upperUnipotent (F := F) u.2⟩ := by
  let S := (glUpperUnipotentSplitting e hF q hq hc hk).default
  let s' : {s : B.unipotentSubgroup F →* W // ∀ a, q (s a) = a.val} :=
    ⟨S.val.comp (Subgroup.inclusion (B.unipotentSubgroup_le_upperUnipotent (F := F))),
      fun a => S.property _⟩
  have h := (blockUnipotentSplitting B e hF q hq hc hk).uniq s'
  exact (congrArg (fun s : {s : B.unipotentSubgroup F →* W // ∀ a, q (s a) = a.val} =>
    s.val u) h).symm

end Splitting

section Cover

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)

/-- The canonical lift of the upper unipotent group of `GL_r` to the cover. -/
noncomputable def kpUpperUnipotentLift : upperUnipotent r F →* σ.Extension :=
  (glUpperUnipotentSplitting n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

theorem projection_kpUpperUnipotentLift (u : upperUnipotent r F) :
    projection σ (kpUpperUnipotentLift σ hn u) = u.val :=
  (glUpperUnipotentSplitting n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property u

/-- The lifted standard radical `Ũ_I` consists of the canonical lifts of `U_I`. -/
theorem mem_kpStandardUnipotent_iff [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LocalSplitData (projection σ))
    (I : Finset (Fin (r - 1))) (x : σ.Extension) :
    x ∈ kpStandardUnipotent σ D hn I ↔
      ∃ u : upperUnipotent r F, u.val ∈ (kpRootShape r I).unipotentSubgroup F ∧
        kpUpperUnipotentLift σ hn u = x := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v.val, (kpRootShape r I).unipotentSubgroup_le_upperUnipotent (F := F) v.2⟩, v.2,
      (blockUnipotentSplitting_apply hn (projection_surjective σ) σ.ker_projection_le_center
        (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) (kpRootShape r I) v).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u.val, hu⟩,
      blockUnipotentSplitting_apply hn (projection_surjective σ) σ.ker_projection_le_center
        (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) (kpRootShape r I) ⟨u.val, hu⟩⟩

/-- Conjugating a lifted standard radical: if `y ∈ Ũ_A` and the image of `x y x⁻¹` in `GL_r`
lies in `U_B`, then `x y x⁻¹ ∈ Ũ_B`. -/
theorem conj_mem_kpStandardUnipotent [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LocalSplitData (projection σ))
    {A B : Finset (Fin (r - 1))} {x y : σ.Extension}
    (hy : y ∈ kpStandardUnipotent σ D hn A)
    (hB : projection σ x * projection σ y * (projection σ x)⁻¹ ∈
      (kpRootShape r B).unipotentSubgroup F) :
    x * y * x⁻¹ ∈ kpStandardUnipotent σ D hn B := by
  obtain ⟨u, -, rfl⟩ := (mem_kpStandardUnipotent_iff σ hn D A y).mp hy
  rw [projection_kpUpperUnipotentLift] at hB
  have hN := (kpRootShape r B).unipotentSubgroup_le_upperUnipotent (F := F) hB
  rw [kpUpperUnipotentLift, conj_glUpperUnipotentSplitting hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) x u hN]
  exact (mem_kpStandardUnipotent_iff σ hn D B _).mpr ⟨_, hB, rfl⟩

end Cover

end Langlands.KazhdanPatterson
