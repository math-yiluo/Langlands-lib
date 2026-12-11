import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussLevelIdeal
import Langlands.Covering.KazhdanPatterson.KPNumberFieldTameSplittings
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof

/-! # The finite local ideals of the rank-two congruence level -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum KTheory
open Langlands.Global Langlands.Global.CompletionPadic WeilHilbertSymbol
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField _root_.Topology WithZero

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

set_option quotPrecheck false in
local notation "F[" v "]" => (NumberField.HeightOneSpectrum.adicAbv K v).Completion

private abbrev placeIntegers (v : FinitePlace K) : Subring (F[v]) :=
  kpNumberFieldIntegralRings (K := K) (Sum.inl v)

local notation "O[" v "]" => placeIntegers v

private def kpGaussPlaceValuation (v : FinitePlace K) : Valuation (F[v]) ℤᵐ⁰ :=
  (Valued.v : Valuation (FiniteCompletion K v) ℤᵐ⁰).comap (finitePlaceCompletionRingEquiv v).toRingHom

private theorem mem_integral_iff (v : FinitePlace K) (x : F[v]) :
    kpGaussPlaceValuation v x ≤ 1 ↔ x ∈ O[v] := by
  change Valued.v (finitePlaceCompletionRingEquiv v x) ≤ 1 ↔ _
  rw [← mem_adicCompletionIntegers]
  exact (finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
    ((finitePlaceCompletion_mem_integers_iff_norm_le_one (NumberField.HeightOneSpectrum.adicAbv K v)
      (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
      (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)

/-- The ideal at depth `a` in the integral ring of the Hilbert-symbol completion. -/
def kpRankTwoGaussLocalIdeal (v : FinitePlace K) (a : ℕ) : Ideal (O[v]) where
  carrier := {x | kpGaussPlaceValuation v (x : F[v]) ≤ WithZero.exp (-(a : ℤ))}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change kpGaussPlaceValuation v ((x : F[v]) + (y : F[v])) ≤ _
    exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  smul_mem' c x hx := by
    change kpGaussPlaceValuation v ((c : F[v]) * (x : F[v])) ≤ _
    have hc := (mem_integral_iff v (c : F[v])).mpr c.property
    rw [map_mul]
    exact (mul_le_of_le_one_left' hc).trans hx

private theorem finitePlaceComparison_algebraMap (v : FinitePlace K) (x : K) :
    finitePlaceCompletionRingEquiv v (algebraMap K (F[v]) x) = algebraMap K (FiniteCompletion K v) x := by
  rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
  rfl

/-- At each place in `S`, the local ideal extends the product of prime ideal powers. -/
theorem mem_kpRankTwoGaussLocalIdeal_iff {S : Finset (FinitePlace K)}
    (a : FinitePlace K → ℕ) {v : FinitePlace K} (hv : v ∈ S) (x : O[v]) :
    x ∈ kpRankTwoGaussLocalIdeal v (a v) ↔
      ∃ b ∈ kpRankTwoGaussLevelIdeal S a, ∃ z : O[v],
        (x : F[v]) = algebraMap K (F[v]) ((b : 𝓞 K) : K) * z := by
  let E := finitePlaceCompletionRingEquiv v
  change Valued.v (E (x : F[v])) ≤ WithZero.exp (-(a v : ℤ)) ↔ _
  rw [kpRankTwoGaussLevelIdeal_mem_local_iff a hv]
  constructor
  · rintro ⟨b, hb, z, hz⟩
    have hO : E.symm (z : FiniteCompletion K v) ∈ O[v] := by
      apply (mem_integral_iff v _).mp
      change Valued.v (E (E.symm (z : FiniteCompletion K v))) ≤ 1
      rw [RingEquiv.apply_symm_apply]
      exact z.property
    refine ⟨b, hb, ⟨E.symm z, hO⟩, E.injective ?_⟩
    rwa [map_mul, RingEquiv.apply_symm_apply, finitePlaceComparison_algebraMap]
  · rintro ⟨b, hb, z, hz⟩
    refine ⟨b, hb, ⟨E (z : F[v]), (mem_adicCompletionIntegers (𝓞 K) K v).mpr
      ((mem_integral_iff v _).mpr z.property)⟩, ?_⟩
    change E (x : F[v]) = _
    rw [hz, map_mul, finitePlaceComparison_algebraMap]

/-- In the Hilbert-symbol completion the images of the depth ideals eventually lie in any
    given neighborhood of zero. -/
theorem eventually_kpRankTwoGaussLocalIdeal_subset (v : FinitePlace K)
    {U : Set (F[v])} (hU : U ∈ 𝓝 (0 : F[v])) :
    ∃ m : ℕ, ∀ b ≥ m, ∀ x ∈ kpRankTwoGaussLocalIdeal v b, (x : F[v]) ∈ U := by
  let E := finitePlaceCompletionRingEquiv v
  have hE : Continuous (E.symm : FiniteCompletion K v → F[v]) :=
    (finitePlaceCompletionContinuousMulEquiv v).symm.continuous
  have h : E.symm ⁻¹' U ∈ 𝓝 (0 : FiniteCompletion K v) :=
    (hE.tendsto' 0 0 (map_zero E.symm)) hU
  obtain ⟨k, hk⟩ := (topologicalData v).exists_additiveLattice_subset h
  refine ⟨(-k).toNat, fun b hb x hx => ?_⟩
  have he : -(b : ℤ) ≤ k := by omega
  have hx' : E (x : F[v]) ∈ (topologicalData v).additiveLattice k := by
    rw [Hecke.mem_additiveLattice_iff_valued]
    exact (show Valued.v (E (x : F[v])) ≤ WithZero.exp (-(b : ℤ)) from hx).trans
      (WithZero.exp_le_exp.mpr he)
  have hmem := hk hx'
  change E.symm (E (x : F[v])) ∈ U at hmem
  simpa only [RingEquiv.symm_apply_apply] using hmem

/-- The associated principal congruence subgroups eventually lie in any given neighborhood
    of the identity in `GL₂`. -/
theorem eventually_kpRankTwoGaussPrincipalCongruence_subset (v : FinitePlace K)
    {U : Set (GeneralLinear 2 (F[v]))} (hU : U ∈ 𝓝 (1 : GeneralLinear 2 (F[v]))) :
    ∃ m : ℕ, ∀ b ≥ m, (Conductor.principalCongruenceSubgroup (O[v]) 1
      (kpRankTwoGaussLocalIdeal v b) : Set (GeneralLinear 2 (F[v]))) ⊆ U := by
  obtain ⟨a, _, ha⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset (F[v]) 1 hU
  let T := (ValuativeRel.valuation (F[v])).integer
  let J : Ideal T := IsLocalRing.maximalIdeal T ^ a
  let W : Set (F[v]) := Subtype.val '' (J : Set T)
  have hW : W ∈ 𝓝 (0 : F[v]) := by
    apply ((Valuation.isOpen_integer (v := ValuativeRel.valuation (F[v]))).isOpenEmbedding_subtypeVal.isOpenMap
      _ (IsLocalRing.isOpen_maximalIdeal_pow T a)).mem_nhds
    exact ⟨0, zero_mem J, rfl⟩
  obtain ⟨m, hm⟩ := eventually_kpRankTwoGaussLocalIdeal_subset v hW
  refine ⟨m, fun b hb g hg => ha ?_⟩
  change g ∈ Conductor.principalCongruenceSubgroup T 1 J
  change g ∈ Conductor.principalCongruenceSubgroup (O[v]) 1 (kpRankTwoGaussLocalIdeal v b) at hg
  rw [Conductor.mem_principalCongruenceSubgroup_iff] at hg ⊢
  have h {z : F[v]} (hz : ∃ x : O[v], x ∈ kpRankTwoGaussLocalIdeal v b ∧ (x : F[v]) = z) :
      ∃ y : T, y ∈ J ∧ (y : F[v]) = z := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact hm b hb x hx
  exact ⟨fun i j => h (hg.1 i j), fun i j => h (hg.2 i j)⟩

end Langlands.KazhdanPatterson
