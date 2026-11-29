import Langlands.BushnellKutzko.HeisenbergCharacterLocalData
import Langlands.BushnellKutzko.HeisenbergRepresentation
import Langlands.BushnellKutzko.NormalizerProof
import Mathlib.FieldTheory.Finite.Basic

/-! # Prime-power indices, degree and determinant exponent of the Heisenberg representation -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko.MaximalOrderBetaExtension

universe uF uV uW

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ
local notation "p" => (ringChar (IsLocalRing.ResidueField 𝒪[F]))

section UnitFiltration

variable (L : LatticeChain 𝒪[F] F V)

/-- The index `[U^i(𝔄) : U^{i+1}(𝔄)]`, `i ≥ 1`, is a power of the residue characteristic. -/
theorem unitFiltration_succ_relIndex_eq_pow (i : ℕ) (hi : 1 ≤ i) :
    ∃ d : ℕ, (L.unitFiltration (i + 1)).relIndex (L.unitFiltration i) = p ^ d := by
  let T := (L.endFiltration (i + 1 : ℕ)).comap (L.endFiltration (i : ℤ)).subtype
  let Q := (L.endFiltration (i : ℤ)) ⧸ T
  let k := 𝓀[F]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hP : 𝓂[F] • L.endFiltration (i : ℤ) ≤ L.endFiltration (i + 1 : ℕ) := by
    rw [hπ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
      ← L.endFiltration_add_period_eq_smul hπ]
    apply L.endFiltration_antitone
    have := L.period_pos
    exact_mod_cast (show i + 1 ≤ i + L.period by omega)
  have hann : Module.IsTorsionBySet 𝒪[F] Q (𝓂[F] : Set 𝒪[F]) :=
    (Module.isTorsionBySet_quotient_iff _ _).mpr fun x a ha =>
      hP (Submodule.smul_mem_smul ha x.property)
  let _ : Module k Q := hann.module
  let _ : IsScalarTower 𝒪[F] k Q := hann.isScalarTower
  let _ : Module.Finite 𝒪[F] (L.endFiltration (i : ℤ)) :=
    Module.Finite.iff_fg.mpr (L.fg_endFiltration i)
  let _ : Module.Finite k Q := Module.Finite.of_restrictScalars_finite 𝒪[F] k Q
  let _ : Finite Q := Module.finite_of_finite k
  let _ : Fintype k := Fintype.ofFinite _
  let _ : Fintype Q := Fintype.ofFinite _
  obtain ⟨f, _, hcard⟩ := FiniteField.card k (ringChar k)
  let hbound : i + 1 ≤ i + i := by omega
  let ϕ := L.unitFiltrationToQuotient hbound
  have hker : ϕ.ker = (L.unitFiltration (i + 1)).subgroupOf (L.unitFiltration i) :=
    Subgroup.ext (L.mem_ker_unitFiltrationToQuotient hbound)
  have hrange : ϕ.range = ⊤ :=
    MonoidHom.range_eq_top.mpr (L.unitFiltrationToQuotient_surjective hbound hi)
  refine ⟨f * Module.finrank k Q, ?_⟩
  change ((L.unitFiltration (i + 1)).subgroupOf (L.unitFiltration i)).index = _
  rw [← hker, Subgroup.index_ker, hrange]
  change Nat.card (⊤ : Subgroup (Multiplicative Q)) = _
  rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    Module.card_eq_pow_finrank (K := k), hcard, ← pow_mul]

/-- The index `[U^1(𝔄) : U^{j+1}(𝔄)]` is a power of the residue characteristic. -/
theorem unitFiltration_relIndex_one_eq_pow (j : ℕ) :
    ∃ d : ℕ, (L.unitFiltration (j + 1)).relIndex (L.unitFiltration 1) = p ^ d := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨d, hd⟩ := unitFiltration_succ_relIndex_eq_pow L (j + 1) (by omega)
    obtain ⟨e, he⟩ := ih
    refine ⟨d + e, ?_⟩
    have h := Subgroup.relIndex_mul_relIndex (L.unitFiltration (j + 1 + 1))
      (L.unitFiltration (j + 1)) (L.unitFiltration 1)
      (L.unitFiltration_antitone (by omega)) (L.unitFiltration_antitone (by omega))
    rw [← h, hd, he, pow_add]

/-- If `K ≤ U^1(𝔄)` and `H` contains some `U^j(𝔄)` with `j ≥ 1`, then `[K : H ∩ K]` is a power
of the residue characteristic. -/
theorem relIndex_eq_pow_of_unitFiltration_le {H K : Subgroup G} (hK : K ≤ L.unitFiltration 1)
    {j : ℕ} (hj : 1 ≤ j) (hdeep : L.unitFiltration j ≤ H) : ∃ d : ℕ, H.relIndex K = p ^ d := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, hc⟩ := unitFiltration_relIndex_one_eq_pow L n
  have hnormal : L.unitFiltration 1 ≤ Subgroup.normalizer (L.unitFiltration (n + 1) : Set G) := by
    rw [(normalizer F V L).2.2.1 (n + 1)]
    exact ((normalizer F V L).1 1).1
  let _ : ((L.unitFiltration (n + 1)).subgroupOf (L.unitFiltration 1)).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hnormal
  have hdiv : (L.unitFiltration (n + 1)).relIndex K ∣
      (L.unitFiltration (n + 1)).relIndex (L.unitFiltration 1) := by
    rw [← Subgroup.relIndex_subgroupOf (H := L.unitFiltration (n + 1)) hK]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  have hdiv' : H.relIndex K ∣ p ^ c := hc ▸
    (Subgroup.relIndex_dvd_of_le_left K hdeep).trans hdiv
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow (CharP.prime_ringChar 𝓀[F])).mp hdiv'
  exact ⟨d, hd⟩

end UnitFiltration

section Heisenberg

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : Module.End F V) (tail : List (Module.End F V))

/-- **Prime-power degree and determinant exponent.** Let `ψ` be an additive character with the
conductor convention of BK93 (`IsBKAdditiveCharacter`), and let `η` be a representation of
`J¹(β, 𝔄)` acting on `H¹(β, 𝔄)` by the scalars of a simple character `θ ∈ C(𝔄, 0, β)` for `ψ`,
with `(dim η)² = [J¹ : H¹]`. Then `dim η` is a power of the residue characteristic `p`, and the
determinant of every `η(j)` has `p`-power order. -/
theorem heisenberg_finrank_det_eq_pow {ψ : AddChar F ℂ} (hψ : IsBKAdditiveCharacter ψ)
    {θ : simpleHGroup L n β tail 1 →* ℂˣ} (hθ : θ ∈ simpleCharacters ψ L n β tail 0)
    (η : Representation ℂ (simpleJGroup L n β tail 1) W)
    (hscalar : ∀ h : simpleHGroup L n β tail 1,
      η (Subgroup.inclusion (simpleHGroup_le_simpleJGroup L n β tail 1) h) =
        (θ h : ℂ) • LinearMap.id)
    (hdim : Module.finrank ℂ W ^ 2 =
      (simpleHGroup L n β tail 1).relIndex (simpleJGroup L n β tail 1)) :
    (∃ d : ℕ, Module.finrank ℂ W = p ^ d) ∧
      ∃ e : ℕ, ∀ g : simpleJGroup L n β tail 1, LinearMap.det (η g) ^ (p ^ e) = 1 := by
  obtain ⟨k, hk, hθk⟩ := simpleCharacter_trivial_on_deep_units L n hψ β tail 0 hθ
  have hJ : simpleJGroup L n β tail 1 ≤ L.unitFiltration 1 :=
    simpleJGroup_le_unitFiltration L n β tail 1
  obtain ⟨c, hc⟩ := relIndex_eq_pow_of_unitFiltration_le L hJ hk
    (show L.unitFiltration k ≤ simpleHGroup L n β tail 1 from fun g hg => (hθk g hg).choose)
  have hdvd : Module.finrank ℂ W ∣ p ^ c := by
    rw [← hc, ← hdim, pow_two]
    exact dvd_mul_right _ _
  obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow (CharP.prime_ringChar 𝓀[F])).mp hdvd
  refine ⟨⟨d, hd⟩, ?_⟩
  let N : Subgroup G := η.ker.map (simpleJGroup L n β tail 1).subtype
  have hN : L.unitFiltration k ≤ N := by
    intro g hg
    obtain ⟨h, he⟩ := hθk g hg
    let u : simpleJGroup L n β tail 1 :=
      Subgroup.inclusion (simpleHGroup_le_simpleJGroup L n β tail 1) ⟨g, h⟩
    refine ⟨u, ?_, rfl⟩
    change η u = 1
    rw [hscalar, he]
    simp only [Units.val_one, one_smul]
    rfl
  obtain ⟨e, he⟩ := relIndex_eq_pow_of_unitFiltration_le L hJ hk hN
  have hs : N.subgroupOf (simpleJGroup L n β tail 1) = η.ker :=
    Subgroup.comap_map_eq_self_of_injective (simpleJGroup L n β tail 1).subtype_injective _
  have hindex : η.ker.index = p ^ e := by
    rw [← hs]
    exact he
  refine ⟨e, fun g => ?_⟩
  have hpow : g ^ (p ^ e) ∈ η.ker := hindex ▸ η.ker.pow_index_mem g
  have hg : η (g ^ (p ^ e)) = 1 := hpow
  rw [map_pow] at hg
  exact (map_pow LinearMap.det (η g) _).symm.trans
    ((congrArg LinearMap.det hg).trans (map_one LinearMap.det))

end Heisenberg

end Langlands.BushnellKutzko.MaximalOrderBetaExtension
