import Langlands.Covering.KazhdanPatterson.KPSphericalBasisNormalization
import Langlands.Covering.KazhdanPatterson.KPSphericalEigenvalue

/-! # Spherical eigenvalues as sums on ordinary Cartan quotients -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.TorusConjugateIntegral Conductor Multiplicative

variable {F Γ₀ E C : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] [Group E] [Group C]
  {v : Valuation F Γ₀} {m : ℕ} (M : CoverSphericalModel v m E C)
  (b : SphericalDominantExponents m)

local notation "K" => integralSubgroup v.integer m
local notation "Q" => E ⧸ (M.κ.range ⊔ M.ζ.range)
local notation "t" => M.t (ofAdd b.val)

/-- The subgroup of integral matrices remaining integral after conjugation by the
inverse projected Cartan representative. -/
def cartanStabilizer : Subgroup (K) :=
  (conjIntegral v M.ϖ (M.n • b.val)).subgroupOf K

theorem cartan_mk_eq_iff (k l : K) :
    (QuotientGroup.mk (M.κ k * t) : Q) = QuotientGroup.mk (M.κ l * t) ↔
      (QuotientGroup.mk k : K ⧸ M.cartanStabilizer b) = QuotientGroup.mk l := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  have he : (M.κ k * t)⁻¹ * (M.κ l * t) = (t)⁻¹ * M.κ (k⁻¹ * l) * t := by
    rw [map_mul, map_inv, mul_inv_rev]
    group
  rw [he]
  constructor
  · intro h
    let : M.ζ.range.Normal := Subgroup.normal_of_le_center (by
      rintro _ ⟨c, rfl⟩
      exact Subgroup.mem_center_iff.mpr fun g => (M.ζ_comm c g).symm)
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨c, rfl⟩, heq⟩ := Subgroup.mem_sup_of_normal_right.mp h
    obtain ⟨a, ha⟩ := M.proj_ζ c
    have hp := congrArg M.proj (heq.symm.trans (M.ζ_comm c _).symm)
    simp only [map_mul, map_inv, M.proj_t, M.proj_κ, ha, toAdd_ofAdd] at hp
    exact mem_conjIntegral_of_conj_eq_scalar_mul (k⁻¹ * l).property p.property hp
  · intro h
    have ha : Antitone (M.n • toAdd (ofAdd b.val)) := fun i j hij =>
      nsmul_le_nsmul_right (b.property.1 hij) _
    have hp := M.t_inv_mul_κ_mul_t_of_antitone (ofAdd b.val) ha ⟨(k⁻¹ * l).val, h⟩
    apply (le_sup_left : M.κ.range ≤ M.κ.range ⊔ M.ζ.range)
    exact ⟨_, hp.symm⟩

/-- The ordinary Cartan quotient embeds into the quotient by the lifted integral group
and the central image. -/
def cartanEmbedding : (K ⧸ M.cartanStabilizer b) ↪ Q where
  toFun x := QuotientGroup.mk (M.κ x.out * t)
  inj' := by
    intro x y he
    have h := (M.cartan_mk_eq_iff b x.out y.out).mp he
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h

theorem cartanEmbedding_mk (k : K) :
    M.cartanEmbedding b (QuotientGroup.mk k) = QuotientGroup.mk (M.κ k * t) :=
  (M.cartan_mk_eq_iff b _ k).mpr (QuotientGroup.out_eq' _)

theorem mem_range_cartanEmbedding {g : E} (h : g ∈ sphericalCell M.κ.range M.ζ t) :
    (QuotientGroup.mk g : Q) ∈ Set.range (M.cartanEmbedding b) := by
  obtain ⟨_, ⟨k, rfl⟩, l, hl, c, rfl⟩ := h
  refine ⟨QuotientGroup.mk k, ?_⟩
  rw [M.cartanEmbedding_mk, mul_assoc (M.κ k * t)]
  symm
  apply QuotientGroup.mk_mul_of_mem
  exact (M.κ.range ⊔ M.ζ.range).mul_mem
    ((le_sup_right : M.ζ.range ≤ M.κ.range ⊔ M.ζ.range) ⟨c, rfl⟩)
    ((le_sup_left : M.κ.range ≤ M.κ.range ⊔ M.ζ.range) hl)

variable (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ)
  (hω : ω (ofAdd 1) = M.χ M.tC)

/-- The unnormalized sum of the spherical vector over the ordinary Cartan quotient. -/
def cartanSum : ℂ :=
  ∑ᶠ x : K ⧸ M.cartanStabilizer b, M.sphericalVector ω (M.κ x.out * t)

include hω in
theorem sphericalEigenvalue_eq_cartanSum {φ : E → ℂ} {a : ℂ}
    (hφ : IsSphericalCosetFunction M.κ.range M.ζ M.χ t a φ) :
    M.sphericalEigenvalue ω φ = a * M.cartanSum b ω := by
  let f (x : Q) := φ x.out * M.sphericalVector ω x.out
  let e := M.cartanEmbedding b
  have hmem : ∀ x : Q, x ∉ Set.range e → f x = 0 := by
    intro x hx
    have h : x.out ∉ sphericalCell M.κ.range M.ζ t := fun hg => hx (by
      have := M.mem_range_cartanEmbedding b hg
      rwa [QuotientGroup.out_eq'] at this)
    unfold f
    rw [hφ.2 _ h, zero_mul]
  have hi := hφ.isSphericalHeckeFunction M.κ.range M.χ M.ζ_comm
  rw [sphericalEigenvalue_eq_finsum, cartanSum, mul_finsum]
  calc
    _ = ∑ᶠ x ∈ Set.range e, f x := by
      rw [finsum_mem_def]
      apply finsum_congr
      intro x
      change f x = _
      by_cases hx : x ∈ Set.range e
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hmem x hx]
    _ = ∑ᶠ x, f (e x) := finsum_mem_range e.injective
    _ = _ := by
      apply finsum_congr
      intro x
      have he := sphericalSummand_eq_of_mk_eq M.κ.range M.ζ_comm hi
        (M.isRightSpherical_sphericalVector ω hω) 1 (show
          (QuotientGroup.mk (e x).out : Q) = QuotientGroup.mk (M.κ x.out * t) from
          QuotientGroup.out_eq' (e x))
      rw [one_mul, one_mul, hi.left_mul _ ⟨x.out, rfl⟩,
        sphericalCosetFunction_self M.κ.range M.χ hφ] at he
      exact he

include hω in
theorem sphericalVector_cartan_eq_of_mk_eq {k l : K}
    (h : (QuotientGroup.mk k : K ⧸ M.cartanStabilizer b) = QuotientGroup.mk l) :
    M.sphericalVector ω (M.κ k * t) = M.sphericalVector ω (M.κ l * t) := by
  obtain ⟨φ, hφ⟩ := M.sphericalCosetFunction_exists_t (ofAdd b.val) 1
  have hi := hφ.isSphericalHeckeFunction M.κ.range M.χ M.ζ_comm
  have he := sphericalSummand_eq_of_mk_eq M.κ.range M.ζ_comm hi
    (M.isRightSpherical_sphericalVector ω hω) 1 ((M.cartan_mk_eq_iff b k l).mpr h)
  rwa [one_mul, one_mul, hi.left_mul _ ⟨k, rfl⟩, hi.left_mul _ ⟨l, rfl⟩,
    sphericalCosetFunction_self M.κ.range M.χ hφ, one_mul, one_mul] at he

include hω in
/-- A sum at any finer finite level counts each term with multiplicity equal to the
relative index. The left translate by `p` permutes the terms at that level. -/
theorem sum_sphericalVector_cartan (J : Subgroup (K)) [Fintype (K ⧸ J)]
    (hle : J ≤ M.cartanStabilizer b) (p : K) :
    ∑ x : K ⧸ J, M.sphericalVector ω (M.κ (p * x.out) * t) =
      (J.relIndex (M.cartanStabilizer b) : ℂ) * M.cartanSum b ω := by
  classical
  let H := M.cartanStabilizer b
  let e := Subgroup.quotientEquivProdOfLE hle
  let : Finite ((K ⧸ H) × (H ⧸ J.subgroupOf H)) := Finite.of_equiv _ e
  let : Finite (K ⧸ H) := Finite.of_injective (fun x => (x, (QuotientGroup.mk (1 : H) : H ⧸ J.subgroupOf H)))
    (fun _ _ h => congrArg Prod.fst h)
  let : Finite (H ⧸ J.subgroupOf H) := Finite.of_injective (fun x => ((QuotientGroup.mk (1 : K) : K ⧸ H), x))
    (fun _ _ h => congrArg Prod.snd h)
  let : Fintype (K ⧸ H) := Fintype.ofFinite _
  let : Fintype (H ⧸ J.subgroupOf H) := Fintype.ofFinite _
  let f (x : K ⧸ H) := M.sphericalVector ω (M.κ x.out * t)
  let u := (MulAction.toPerm p : (K ⧸ J) ≃ (K ⧸ J)).trans e
  calc
    _ = ∑ x : K ⧸ J, f (u x).1 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      apply M.sphericalVector_cartan_eq_of_mk_eq b ω hω
      rw [QuotientGroup.out_eq']
      have hx : (QuotientGroup.mk (p * x.out) : K ⧸ J) = p • x := by
        change p • (QuotientGroup.mk x.out : K ⧸ J) = p • x
        rw [QuotientGroup.out_eq']
      exact congrArg (Subgroup.quotientMapOfLE hle) hx
    _ = ∑ x : (K ⧸ H) × (H ⧸ J.subgroupOf H), f x.1 :=
      Equiv.sum_comp u (fun x => f x.1)
    _ = _ := by
      change _ = (Nat.card (H ⧸ J.subgroupOf H) : ℂ) * ∑ᶠ x, f x
      rw [Fintype.sum_prod_type, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype,
        Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Langlands.KazhdanPatterson.CoverSphericalModel

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear.Iwasawa Multiplicative

variable {F E C : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group E] [Group C] {m : ℕ}
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)

theorem sphericalEigenvalue_normalizedCartanFunction (b : SphericalDominantExponents m)
    (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ) (hω : ω (ofAdd 1) = M.χ M.tC) :
    M.sphericalEigenvalue ω (M.normalizedCartanFunction b) =
      kpDiagonalHalfModulus F ((uniformizerDiagonal M.ϖ b.val) ^ M.n) * M.cartanSum b ω :=
  M.sphericalEigenvalue_eq_cartanSum b ω hω (M.isSphericalCosetFunction_normalizedCartanFunction b)

end Langlands.KazhdanPatterson.CoverSphericalModel
