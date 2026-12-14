import Langlands.Covering.KazhdanPatterson.KPSphericalEigenvalue
import Langlands.Covering.KazhdanPatterson.KPSphericalLattice

/-! # Coordinates for the Iwasawa part of a spherical Hecke sum -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open Multiplicative Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa Langlands.Conductor
  Langlands.GeneralLinear.TorusConjugateIntegral

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation F Γ₀} {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel v m E C)

local notation "Q" => E ⧸ (M.κ.range ⊔ M.ζ.range)
local notation "U" => upperUnipotent (m + 1) F
local notation "L" => Fin (m + 1) → ℤ

private theorem exists_right_factor {x y : E}
    (h : (QuotientGroup.mk x : Q) = QuotientGroup.mk y) :
    ∃ c k, y = x * M.ζ c * M.κ k := by
  let : M.ζ.range.Normal := Subgroup.normal_of_le_center (by
    rintro _ ⟨c, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun g => (M.ζ_comm c g).symm)
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨c, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_right.mp
    (QuotientGroup.eq.mp h)
  exact ⟨c, k, by rw [mul_assoc, M.ζ_comm, he, mul_inv_cancel_left]⟩

/-- Fixing the last exponent removes the ambiguity from scalar translations. -/
theorem exists_radical_rep (q : Q) (h : M.IsIwasawaForm q.out) (l : ℤ) :
    ∃ (b : L) (u : U), b (Fin.last m) = l ∧
      q = QuotientGroup.mk (M.t (ofAdd b) * M.nU u) := by
  obtain ⟨⟨x, a, c, k⟩, hx⟩ := h
  change q.out = M.nU x * M.t a * M.ζ c * M.κ k at hx
  let d := l - a.toAdd (Fin.last m)
  let b : L := a.toAdd + d • (1 : L)
  have ht : M.t (ofAdd b) = M.t a * M.ζ (M.tC ^ d) := by
    rw [map_zpow, M.ζ_tC, ← map_zpow, ← map_mul, ← ofAdd_zsmul]
    rfl
  have hu := torus_inv_conj_mem_upperUnipotent M.ϖ (M.n • (ofAdd b).toAdd) x.2
  refine ⟨b, ⟨_, hu⟩, by simp [b, d], ?_⟩
  rw [← M.t_inv_conj_nU (ofAdd b) x hu, ← mul_assoc, mul_inv_cancel_left, ht,
    ← mul_assoc]
  calc
    q = (QuotientGroup.mk q.out : Q) := (QuotientGroup.out_eq' q).symm
    _ = QuotientGroup.mk (M.nU x * M.t a) := by
      rw [hx, mul_assoc (M.nU x * M.t a), M.ζ_comm c]
      exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mul_mem_sup ⟨k, rfl⟩ ⟨c, rfl⟩)
    _ = _ := by
      symm
      apply QuotientGroup.mk_mul_of_mem
      exact (le_sup_right : M.ζ.range ≤ M.κ.range ⊔ M.ζ.range) ⟨_, rfl⟩

/-- The exponent at a fixed last coordinate is an invariant of the coset. -/
theorem radical_rep_unique {b b' : L} {u u' : U} (hl : b (Fin.last m) = b' (Fin.last m))
    (h : (QuotientGroup.mk (M.t (ofAdd b) * M.nU u) : Q) =
      QuotientGroup.mk (M.t (ofAdd b') * M.nU u')) : b = b' := by
  obtain ⟨x, hx, _⟩ := M.t_conj_nU (ofAdd b) u
  obtain ⟨x', hx', _⟩ := M.t_conj_nU (ofAdd b') u'
  rw [mul_inv_eq_iff_eq_mul] at hx hx'
  rw [hx, hx'] at h
  obtain ⟨c, k, hk⟩ := M.exists_right_factor h
  obtain ⟨a, ha⟩ := M.proj_ζ c
  obtain ⟨j, z, hz, haj⟩ := M.scalar_eq_torus_mul a
  have hp := congrArg M.proj hk
  simp only [map_mul, M.proj_nU, M.proj_t, M.proj_κ, ha, haj, toAdd_ofAdd] at hp
  have he : M.n • b' = M.n • b + (fun _ => j) := by
    refine iwasawa_exponent_unique M.hϖ x'.2 x.2 (one_mem _)
      (mul_mem (diagonalUnits_mem v _ fun _ => hz) k.2) ?_
    rw [torus_add, mul_one]
    simpa only [mul_assoc] using hp
  have hj := congrFun he (Fin.last m)
  simp only [Pi.add_apply, Pi.smul_apply, hl] at hj
  have hj0 : j = 0 := by omega
  funext i
  have hi := congrFun he i
  simp only [Pi.add_apply, Pi.smul_apply, hj0, add_zero, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr M.n_ne_zero) hi.symm

/-- At fixed exponent, the equivalence on radical coordinates is the integral subgroup. -/
theorem radical_mk_eq_iff (b : L) (u u' : U) :
    (QuotientGroup.mk (M.t (ofAdd b) * M.nU u) : Q) =
      QuotientGroup.mk (M.t (ofAdd b) * M.nU u') ↔
    (u⁻¹ * u').val ∈ integralSubgroup v.integer m := by
  rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul]
  constructor
  · intro h
    have he : (QuotientGroup.mk 1 : Q) = QuotientGroup.mk (M.nU (u⁻¹ * u')) :=
      QuotientGroup.eq.mpr (by simpa using h)
    obtain ⟨c, k, hk⟩ := M.exists_right_factor he
    obtain ⟨a, ha⟩ := M.proj_ζ c
    exact mem_integral_of_unipotent_eq_scalar_mul (u⁻¹ * u').2 k.2 (by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_one, one_mul, M.proj_nU, M.proj_κ, ha] using congrArg M.proj hk)
  · intro h
    exact (le_sup_left : M.κ.range ≤ M.κ.range ⊔ M.ζ.range)
      ⟨⟨_, h⟩, (M.nU_eq_κ _ _ rfl).symm⟩

local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ

/-- Expansion in lattice characters with representatives covering the nonzero part of
all radical slices whose last exponent is `l`. -/
def RadicalExpansion (φ : E → ℂ) (l : ℤ) : Prop :=
  ∃ (s : Finset (Q)) (B : (Q) → (L)) (u : (Q) → (U)),
    (∀ q ∈ s, B q (Fin.last m) = l ∧ q = QuotientGroup.mk (M.t (ofAdd (B q)) * M.nU (u q))) ∧
    (∀ (b : L) (y : U), b (Fin.last m) = l → φ (M.t (ofAdd b) * M.nU y) ≠ 0 →
      ∃ q ∈ s, B q = b ∧ ((u q)⁻¹ * y).val ∈ integralSubgroup v.integer m) ∧
    ∀ ω : X, ω (ofAdd 1) = M.χ M.tC → M.sphericalEigenvalue ω φ =
      ∑ q ∈ s, φ (M.t (ofAdd (B q)) * M.nU (u q)) * (ω (ofAdd (B q)) : ℂ)

private theorem radical_summand {φ : E → ℂ} (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ)
    (ω : X) (hω : ω (ofAdd 1) = M.χ M.tC) (q : Q) (b : L) (u : U)
    (hq : q = QuotientGroup.mk (M.t (ofAdd b) * M.nU u)) :
    φ q.out * M.sphericalVector ω q.out = φ (M.t (ofAdd b) * M.nU u) * (ω (ofAdd b) : ℂ) := by
  have he := sphericalSummand_eq_of_mk_eq M.κ.range M.ζ_comm hφ
    (M.isRightSpherical_sphericalVector ω hω) 1 ((QuotientGroup.out_eq' q).trans hq)
  have hu := (M.isSemiSpherical_sphericalVector ω hω).nU_mul u 1
  rw [mul_one, M.sphericalVector_one ω hω] at hu
  rwa [one_mul, one_mul, M.sphericalVector_t_mul ω hω, hu, mul_one] at he

theorem radicalExpansion {φ : E → ℂ} (hφ : IsSphericalHeckeFunction M.κ.range M.ζ M.χ φ)
    (hf : (Function.support (fun q : Q => φ q.out)).Finite) (l : ℤ) :
    M.RadicalExpansion φ l := by
  classical
  let s := hf.toFinset.filter (fun q => M.IsIwasawaForm q.out)
  have hs (q : Q) : q ∈ s ↔ φ q.out ≠ 0 ∧ M.IsIwasawaForm q.out := by
    unfold s
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  choose! B u hl hrep using fun q hq => M.exists_radical_rep q ((hs q).mp hq).2 l
  refine ⟨s, B, u, fun q hq => ⟨hl q hq, hrep q hq⟩, ?_, ?_⟩
  · intro b y hb hy
    let q : Q := QuotientGroup.mk (M.t (ofAdd b) * M.nU y)
    let ω : X := SphericalLattice.withCenter (M.χ M.tC) 1
    have he := M.radical_summand hφ ω (SphericalLattice.withCenter_one _ _) q b y rfl
    have hn := (ne_of_eq_of_ne he (mul_ne_zero hy (Units.ne_zero _)))
    have hq : q ∈ s := by
      refine (hs q).mpr ⟨left_ne_zero_of_mul hn, ?_⟩
      by_contra hi
      exact hn (by simp [sphericalVector, hi])
    have heq : (QuotientGroup.mk (M.t (ofAdd (B q)) * M.nU (u q)) : Q) =
        QuotientGroup.mk (M.t (ofAdd b) * M.nU y) := (hrep q hq).symm
    have hB := M.radical_rep_unique ((hl q hq).trans hb.symm) heq
    rw [hB] at heq
    exact ⟨q, hq, hB, (M.radical_mk_eq_iff b _ _).mp heq⟩
  · intro ω hω
    rw [M.sphericalEigenvalue_eq_finsum, finsum_eq_sum_of_support_subset _ (s := s)]
    · exact Finset.sum_congr rfl fun q hq => M.radical_summand hφ ω hω q _ _ (hrep q hq)
    · intro q hq
      refine (hs q).mpr ⟨left_ne_zero_of_mul hq, ?_⟩
      by_contra hi
      exact hq (by simp [sphericalVector, hi])

end Langlands.KazhdanPatterson.CoverSphericalModel
