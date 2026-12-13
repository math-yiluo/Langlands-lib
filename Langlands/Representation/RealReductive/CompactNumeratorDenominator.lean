import Langlands.Representation.RealReductive.CompactNumeratorAlgebra
import Langlands.Representation.RealReductive.CompactCartanWeylDifference
import Langlands.Representation.RealReductive.CompactCartanWeightReflection

/-! # Alternation and the compact denominator eigenvalue -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
open FormalCharacter AddMonoidAlgebra

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)

local notation "W" => (𝔱 →ₗ[ℝ] ℂ)
local notation "C" => R.compactPositiveRoots Δ
local notation "S" => R.compactPositiveRootsFinset ht hd
local notation "P" => R.compactCartanWeightPairing 𝔱 ht
local notation "r" => rho C

open private corootEvaluation_pos_of_mem_inversions from
  Langlands.Representation.RealReductive.CompactCartanRhoPairing
open private positive_on_compact_roots_of_simple from
  Langlands.Representation.RealReductive.CompactCartanWeylDifference

variable [ConnectedSpace G]

open Classical in
private theorem reflect_other {α : W} (ha : IsSimpleRoot C α) :
    ∀ β ∈ (S).erase α, R.compactCartanReflectWeight α β ∈ (S).erase α := by
  classical
  let I := R.compactCartanReflectionInversions α S
  let c := R.compactCartanCorootEvaluation α
  let s := R.compactCartanReflectWeight α
  have hm := fun β : W => R.mem_compactPositiveRootsFinset ht hd (α := β)
  have har := ha.1.2.1
  have haa : s α = -α := R.compactCartanReflectWeight_self ht har
  have hs : Function.Involutive s := R.compactCartanReflectWeight_involutive ht har
  obtain ⟨X, _, hx⟩ := id hd
  let p : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  have hp (β : W) : β ∈ S ↔ R.IsCompactRoot 𝔱 β ∧ 0 < p β := by
    rw [hm β]
    change (β ∈ Δ ∧ R.IsCompactRoot 𝔱 β) ↔ _
    rw [hx]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
  have hα := (hm α).mpr ha.1
  have hI : α ∈ I := R.mem_compactCartanReflectionInversions.mpr ⟨hα, by
    change s α ∉ S
    rw [haa]
    intro h
    have := ((hp _).mp h).2
    rw [map_neg] at this
    linarith [((hp α).mp hα).2]⟩
  have hsum : ∑ β ∈ I, c β = c α := by
    unfold I c
    rw [← R.compactCartanCorootEvaluation_sum_eq_sum_inversions ht har,
      R.sum_compactPositiveRootsFinset_eq_two_rho ht hd, map_nsmul,
      R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot R.isInnerType_of_connectedSpace ht hd ha,
      R.compactCartanCorootEvaluation_self ht har, two_nsmul, one_add_one_eq_two]
  have hpos (β : W) (hb : β ∈ I) : 0 < c β :=
    corootEvaluation_pos_of_mem_inversions R hp (fun _ h =>
      (R.isRoot_and_isCompactRoot_reflectWeight R.isInnerType_of_connectedSpace ht ha.1.2 h.1).2 h)
      hα hb
  intro β hb
  obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
  have hmem : s β ∈ S := by
    by_contra hn
    have hβ : β ∈ I.erase α := Finset.mem_erase.mpr ⟨hne,
      R.mem_compactCartanReflectionInversions.mpr ⟨hb, hn⟩⟩
    have hlt : 0 < ∑ γ ∈ I.erase α, c γ :=
      Finset.sum_pos (fun γ h => hpos γ (Finset.mem_erase.mp h).2) ⟨β, hβ⟩
    linarith [Finset.add_sum_erase I c hI]
  refine Finset.mem_erase.mpr ⟨?_, hmem⟩
  intro he
  have he' : β = -α := (hs β).symm.trans ((congrArg s he).trans haa)
  exact (R.mem_compactCartanReflectionInversions.mp hI).2 (by change s α ∈ S; rwa [haa, ← he'])

/-- The compact denominator times a reflection-invariant sum has shifted alternation. -/
theorem compactNumerator_reflect {α : W} (ha : IsSimpleRoot C α) (f : AddMonoidAlgebra ℂ W)
    (hf : ∀ μ, f.coeff (R.compactCartanReflectWeight α μ) = f.coeff μ) (μ : W) :
    (denom S * f).coeff (R.compactCartanReflectWeight α (μ + r) - r) =
      -(denom S * f).coeff μ := by
  classical
  let s := R.compactCartanReflectWeight α
  have hs : Function.Involutive s := R.compactCartanReflectWeight_involutive ht ha.1.2.1
  let e : W ≃+ W := { s.toAddMonoidHom with invFun := s, left_inv := hs, right_inv := hs }
  have he : mapDomainRingEquiv ℂ e f = f := by
    ext ν
    rw [coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
    exact hf ν
  have hr : s r = r - α := by
    unfold s
    rw [R.compactCartanReflectWeight_apply,
      R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot R.isInnerType_of_connectedSpace ht hd ha,
      one_smul]
  rw [map_add, show R.compactCartanReflectWeight α r = _ from hr,
    show s μ + (r - α) - r = e μ - α by change s μ + (r - α) - r = s μ - α; abel]
  exact coeff_reflect S f e α ((R.mem_compactPositiveRootsFinset ht hd).mpr ha.1)
    (R.compactCartanReflectWeight_self ht ha.1.2.1) (R.reflect_other ht hd ha) he μ

include hd in
/-- The shift by the compact half sum makes every dominant weight strictly dominant. -/
theorem compactNumerator_positive {ν : W} (hν : R.IsDominant 𝔱 C ν) :
    ∀ α ∈ S, 0 < P (ν + r) α := by
  have h : ∀ α ∈ C, 0 < P (ν + r) α := by
    apply positive_on_compact_roots_of_simple R ht hd
    intro α ha
    rw [map_add, LinearMap.add_apply, R.compactCartanWeightPairing_eq_rootPairing,
      R.compactCartanWeightPairing_eq_rootPairing]
    have he := R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot
      R.isInnerType_of_connectedSpace ht hd ha
    rw [R.compactCartanCorootEvaluation_apply] at he
    have hp := R.rootPairing_self_pos_of_isEllipticCartan R.isInnerType_of_connectedSpace
      ht.isEllipticCartan ha.1.2.1
    exact add_pos_of_nonneg_of_pos (hν α ha.1) (pos_of_mul_pos_right (he.symm ▸ zero_lt_one :
      0 < (2 / R.rootPairing 𝔱 α α) * R.rootPairing 𝔱 r α) (by positivity))
  exact fun α ha => h α ((R.mem_compactPositiveRootsFinset ht hd).mp ha)

/-- The squared norm increases strictly if an imaginary weight moves nontrivially
in a direction nonnegative on the initial weight. -/
theorem compactNumerator_norm_lt {ν μ : W}
    (hi : R.IsAnalyticallyIntegral 𝔱 ν) (hj : R.IsAnalyticallyIntegral 𝔱 μ)
    (hne : ν ≠ μ) (hle : P (ν + r) ν ≤ P (ν + r) μ) :
    P (ν + r) (ν + r) < P (μ + r) (μ + r) := by
  have hpos := R.compactCartanWeightPairing_self_pos 𝔱 ht
    (R.re_eq_zero_of_isAnalyticallyIntegral ht ((R.analyticallyIntegralForms 𝔱).sub_mem hj hi))
    (sub_ne_zero.mpr hne.symm)
  have he : μ + r = ν + r + (μ - ν) := by abel
  have hid (a b : W) : P (a + b) (a + b) = P a a + P b b + 2 * P a b := by
    simp only [map_add, LinearMap.add_apply, R.compactCartanWeightPairing_comm 𝔱 ht b a]
    ring
  rw [he, hid (ν + r) (μ - ν), map_sub (P (ν + r))]
  linarith

omit [ConnectedSpace G] in
theorem compactNumerator_integral (f : AddMonoidAlgebra ℂ W)
    (hf : ∀ μ, f.coeff μ ≠ 0 → R.IsAnalyticallyIntegral 𝔱 μ)
    (μ : W) (hm : (denom S * f).coeff μ ≠ 0) : R.IsAnalyticallyIntegral 𝔱 μ :=
  support_subgroup S f (R.analyticallyIntegralForms 𝔱) (fun _ h =>
    R.isAnalyticallyIntegral_of_isRoot ht ((R.mem_compactPositiveRootsFinset ht hd).mp h).2.1)
    hf μ hm

/-- The unshifted compact denominator is killed by the shifted quadratic operator. -/
theorem lap_compactDenom : lap P r (denom S) = 0 := by
  classical
  let Q : AddMonoidAlgebra ℂ W := denom S
  let bad := Q.coeff.support.filter fun μ => P (μ + r) (μ + r) ≠ P r r
  have hrefl {α : W} (ha : IsSimpleRoot C α) (μ : W) :
      Q.coeff (R.compactCartanReflectWeight α (μ + r) - r) = -Q.coeff μ := by
    have h (τ : W) : (1 : AddMonoidAlgebra ℂ W).coeff (R.compactCartanReflectWeight α τ) =
        (1 : AddMonoidAlgebra ℂ W).coeff τ := by
      have he := (R.compactCartanReflectWeight_involutive ht ha.1.2.1).injective
      have heq : R.compactCartanReflectWeight α τ = 0 ↔ τ = 0 := map_eq_zero_iff _ he
      by_cases h : τ = 0
      · simp [h]
      · simp [one_def, h, mt heq.mp h]
    simpa [Q] using R.compactNumerator_reflect ht hd ha 1 h μ
  suffices hh : ¬bad.Nonempty by
    ext μ
    rw [lap, coeff_diag]
    by_cases h : Q.coeff μ = 0
    · change _ * Q.coeff μ = 0
      rw [h, mul_zero]
    have he : P (μ + r) (μ + r) = P r r := by
      by_contra hn
      exact hh ⟨μ, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, hn⟩⟩
    rw [he, sub_self, Complex.ofReal_zero, zero_mul]; rfl
  intro hbad
  obtain ⟨X, _, hx⟩ := id hd
  let p : W →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  obtain ⟨ν, hn, hmax⟩ := bad.exists_max_image p hbad
  obtain ⟨hν, hne⟩ := Finset.mem_filter.mp hn
  have hν' := Finsupp.mem_support_iff.mp hν
  have hi : R.IsAnalyticallyIntegral 𝔱 ν := by
    apply R.compactNumerator_integral ht hd 1 _ ν (by simpa using hν')
    intro μ hm
    have hz : μ = 0 := by by_contra h; simp [one_def, h] at hm
    rw [hz]
    exact (R.analyticallyIntegralForms 𝔱).zero_mem
  have hdom : R.IsDominant 𝔱 C ν := by
    apply R.isDominant_compactPositiveRoots_of_simple ht hd
    intro α ha
    let c := R.compactCartanCorootEvaluation α
    let s := R.compactCartanReflectWeight α
    let μ := s (ν + r) - r
    have hm : Q.coeff μ = -Q.coeff ν := hrefl ha ν
    have hμ : μ ∈ bad := by
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [hm]; exact neg_ne_zero.mpr hν'), ?_⟩
      dsimp only [μ, s]
      rw [sub_add_cancel, R.compactCartanWeightPairing_reflect_self ht ha.1.2.1]
      exact hne
    have hlt : 0 < c (ν + r) := by
      rcases lt_trichotomy (c (ν + r)) 0 with h | h | h
      · have hp : 0 < p α := (hx ▸ ha.1.1).2
        have hh := hmax μ hμ
        unfold μ s at hh
        rw [R.compactCartanReflectWeight_apply, map_sub, map_sub, map_add, map_smul,
          smul_eq_mul] at hh
        exact False.elim ((mul_neg_of_neg_of_pos h hp).not_ge (by unfold c; linarith))
      · have he : μ = ν := by
          unfold μ s
          rw [R.compactCartanReflectWeight_apply, show R.compactCartanCorootEvaluation α (ν + r) = 0 from h,
            zero_smul, sub_zero, add_sub_cancel_right]
        rw [he] at hm
        exact False.elim (hν' (by linear_combination hm / 2))
      · exact h
    obtain ⟨k, hk⟩ := R.exists_int_compactCartanCorootEvaluation_of_isAnalyticallyIntegral
      R.isInnerType_of_connectedSpace ht ha.1.2.1 hi
    unfold c at hlt
    rw [map_add, R.compactCartanCorootEvaluation_compactRho_of_isSimpleRoot
      R.isInnerType_of_connectedSpace ht hd ha, hk] at hlt
    have hk' : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have hn' : 0 ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
    rw [← hk, R.compactCartanCorootEvaluation_apply] at hn'
    have hp := R.rootPairing_self_pos_of_isEllipticCartan R.isInnerType_of_connectedSpace
      ht.isEllipticCartan ha.1.2.1
    exact nonneg_of_mul_nonneg_right hn' (by positivity)
  have hnz : ν ≠ 0 := fun h => hne (by simp [h])
  have hlt : P (ν + r) ν < P (ν + r) 0 := by
    by_contra! h
    have he := coeff_of_upper S 1 (P (ν + r)).toAddMonoidHom (R.compactNumerator_positive ht hd hdom)
      ν (by
        intro μ hm
        have hz : μ = 0 := by by_contra hn; simp [one_def, hn] at hm
        exact hz.symm ▸ h)
    apply hν'
    simpa [one_def, hnz, Ne.symm hnz, Q] using he
  have hpos := R.compactCartanWeightPairing_self_pos 𝔱 ht
    (R.re_eq_zero_of_isAnalyticallyIntegral ht hi) hnz
  have hrpos : 0 ≤ P ν (2 • r) := by
    rw [← R.sum_compactPositiveRootsFinset_eq_two_rho ht hd, map_sum]
    refine Finset.sum_nonneg fun α ha => ?_
    rw [R.compactCartanWeightPairing_eq_rootPairing]
    exact hdom _ ((R.mem_compactPositiveRootsFinset ht hd).mp ha)
  rw [map_zero, map_add, LinearMap.add_apply, R.compactCartanWeightPairing_comm 𝔱 ht r ν] at hlt
  rw [two_nsmul, map_add] at hrpos
  linarith

end Langlands.RealReductive.RealReductiveGroup
