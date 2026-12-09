import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumWellDefinedStatement
import Langlands.Global.Factors.HeckeProductFormula
import Langlands.Global.Hecke.AdelicLattice
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison

/-! # Well-definedness of the rank-two restricted Gauss sum -/

noncomputable section

open Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeFunctionalEquation
open Langlands.KTheory Langlands.ClassFieldTheory.Local ValuativeRel
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField nonZeroDivisors RestrictedProduct

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

private theorem coe_ne_zero {S : Finset (FinitePlace K)} {c : R[S]} (hc : c ≠ 0) :
    (c : K) ≠ 0 := fun h => hc (Subtype.ext h)

private theorem map_mem_adicIntegers {S : Finset (FinitePlace K)} (a : R[S])
    {v : FinitePlace K} (hv : v ∉ S) :
    algebraMap K (FiniteCompletion K v) (a : K) ∈ v.adicCompletionIntegers K := by
  rw [mem_adicCompletionIntegers]
  exact (valuedAdicCompletion_eq_valuation' (K := K) v (a : K)).trans_le (a.property v hv)

private theorem exists_congruent_with_local_condition (S : Finset (FinitePlace K))
    (c d : R[S]) (hc : c ≠ 0) (X : K) (U : ∀ v : FinitePlace K, Set (FiniteCompletion K v))
    (hU : ∀ v, U v ∈ 𝓝 0) :
    ∃ a : R[S], ∀ v ∈ S,
      algebraMap K (FiniteCompletion K v) (X * ((d + c * a : R[S]) : K) / (c : K)) ∈ U v := by
  have h (v : FinitePlace K) : ∃ k : ℤ, ((topologicalData v).additiveLattice k : Set _) ⊆
      (fun z => algebraMap K (FiniteCompletion K v) X * z) ⁻¹' U v := by
    apply (topologicalData v).exists_additiveLattice_subset
    have hmul : Continuous (fun z : FiniteCompletion K v =>
        algebraMap K (FiniteCompletion K v) X * z) := continuous_const.mul continuous_id
    exact hmul.continuousAt.preimage_mem_nhds (by simpa only [mul_zero] using hU v)
  choose m hm using h
  obtain ⟨a, ha, ha'⟩ := Hecke.exists_approx S
    (fun v => algebraMap K (FiniteCompletion K v) (-((d : K) / (c : K)))) m
  let aS : R[S] := ⟨a, fun v hv => by
    simpa only [WithZero.exp_zero] using (Hecke.algebraMap_mem_additiveLattice_iff v a 0).mp
      (ha' v hv)⟩
  refine ⟨aS, fun v hv => ?_⟩
  have heq : X * ((d + c * aS : R[S]) : K) / (c : K) =
      X * (a - -((d : K) / (c : K))) := by
    change X * ((d : K) + (c : K) * a) / (c : K) = _
    field_simp [coe_ne_zero hc]
    ring
  rw [heq, map_mul, map_sub]
  exact hm v (ha v hv)

private theorem finite_quotient {S : Finset (FinitePlace K)} (c : R[S]) (hc : c ≠ 0) :
    Finite (R[S] ⧸ Ideal.span {c}) := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span {c})
  let f := q.comp (algebraMap (𝓞 K) R[S])
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := exists_congruent_with_local_condition S c d hc (c : K)
      (fun v => (topologicalData v).additiveLattice 0)
      (fun v => ((topologicalData v).isOpen_additiveLattice 0).mem_nhds (zero_mem _))
    let y : R[S] := d + c * a
    have hy (v : FinitePlace K) : v.valuation K (y : K) ≤ 1 := by
      by_cases hv : v ∈ S
      · have hy' := ha v hv
        rw [mul_comm (c : K), mul_div_cancel_right₀ _ (coe_ne_zero hc)] at hy'
        simpa only [WithZero.exp_zero] using
          (Hecke.algebraMap_mem_additiveLattice_iff v (y : K) 0).mp hy'
      · exact y.property v hv
    obtain ⟨b, hb⟩ := mem_integers_of_valuation_le_one K (y : K) hy
    have hb' : algebraMap (𝓞 K) R[S] b = y := Subtype.ext hb
    refine ⟨b, ?_⟩
    change q (algebraMap (𝓞 K) R[S] b) = q d
    rw [hb', Ideal.Quotient.eq]
    change (d + c * a) - d ∈ Ideal.span {c}
    rw [add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
  obtain ⟨b, e, he⟩ := IsLocalization.exists_mk'_eq (𝓞 K)⁰ (c : K)
  rw [IsFractionRing.mk'_eq_div] at he
  have hb : b ≠ 0 := by
    intro h
    apply coe_ne_zero hc
    simpa [h] using he.symm
  have he0 : algebraMap (𝓞 K) K (e : 𝓞 K) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr (nonZeroDivisors.ne_zero e.property)
  have hb' : algebraMap (𝓞 K) R[S] b = c * algebraMap (𝓞 K) R[S] (e : 𝓞 K) :=
    Subtype.ext ((div_eq_iff he0).mp he)
  have hk : RingHom.ker f ≠ ⊥ := by
    intro h
    apply hb
    have hmem : b ∈ RingHom.ker f := by
      change q (algebraMap (𝓞 K) R[S] b) = 0
      rw [hb', Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    simpa [h] using hmem
  let : Finite (𝓞 K ⧸ RingHom.ker f) := Ring.HasFiniteQuotients.finiteQuotient hk
  refine Finite.of_surjective (RingHom.kerLift f) (fun x => ?_)
  obtain ⟨b, hb⟩ := hf x
  exact ⟨Ideal.Quotient.mk _ b, hb⟩

private theorem exists_small_lattice (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (v : FinitePlace K) : ∃ k : ℤ, ∀ z ∈ (topologicalData v).additiveLattice k,
      ∀ y : v.adicCompletionIntegers K, ψ (finiteAdditiveInclusion K v (z * y)) = 1 := by
  let θ := ψ.compAddMonoidHom (finiteAdditiveInclusion K v)
  have hθ : Continuous θ := hψ.comp (continuous_finiteAdditiveInclusion K v)
  let U : Set (FiniteCompletion K v) := {z | ‖(θ z : ℂ) - 1‖ < (1 / 2 : ℝ)}
  have hU : U ∈ 𝓝 0 := by
    apply (isOpen_lt ((continuous_subtype_val.comp hθ).sub continuous_const).norm
      continuous_const).mem_nhds
    change ‖(θ 0 : ℂ) - 1‖ < (1 / 2 : ℝ)
    simp
  obtain ⟨k, hk⟩ := (topologicalData v).exists_additiveLattice_subset hU
  refine ⟨k, fun z hz y => ?_⟩
  have hzy : z * (y : FiniteCompletion K v) ∈ (topologicalData v).additiveLattice k := by
    rw [Hecke.mem_additiveLattice_iff_valued] at hz ⊢
    rw [map_mul]
    have hy : Valued.v (y : FiniteCompletion K v) ≤ 1 := y.property
    exact (mul_le_of_le_one_right' hy).trans hz
  change θ (z * (y : FiniteCompletion K v)) = 1
  apply Subtype.ext
  apply Langlands.complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro j
  have hj := hk (((topologicalData v).additiveLattice k).nsmul_mem hzy j)
  change ‖(θ (j • (z * (y : FiniteCompletion K v))) : ℂ) - 1‖ < (1 / 2 : ℝ) at hj
  simpa only [AddChar.map_nsmul_eq_pow, Circle.coe_pow] using hj

private theorem exists_representativeSet (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (S : Finset (FinitePlace K)) (X : K) (c : R[S]) (hc : c ≠ 0) :
    ∃ T, IsKPRestrictedGaussRepresentativeSet ψ S X c T := by
  classical
  let := finite_quotient c hc
  let q := Ideal.Quotient.mk (Ideal.span {c})
  let A := {x : R[S] ⧸ Ideal.span {c} // IsUnit x}
  let := Fintype.ofFinite A
  choose k hk using exists_small_lattice ψ hψ
  have h (x : A) : ∃ d : R[S], q d = x.val ∧ ∀ v ∈ S, ∀ y : v.adicCompletionIntegers K,
      ψ (finiteAdditiveInclusion K v
        (algebraMap K (FiniteCompletion K v) (X * (d : K) / (c : K)) * y)) = 1 := by
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective x.val
    obtain ⟨a, ha⟩ := exists_congruent_with_local_condition S c d hc X
      (fun v => (topologicalData v).additiveLattice (k v))
      (fun v => ((topologicalData v).isOpen_additiveLattice (k v)).mem_nhds (zero_mem _))
    refine ⟨d + c * a, ?_, fun v hv y => hk v _ (ha v hv) y⟩
    have hcq : q c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_add, map_mul, hcq, zero_mul, add_zero, hd]
  choose d hd hb using h
  let T : Finset R[S] := Finset.univ.image d
  have hmem {z : R[S]} (hz : z ∈ (T : Set R[S])) : ∃ x : A, d x = z := by
    obtain ⟨x, _, hxd⟩ := Finset.mem_image.mp hz
    exact ⟨x, hxd⟩
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := hmem hz
    change IsUnit (q (d x))
    rw [hd x]
    exact x.property
  · intro a ha b hb' hab
    obtain ⟨x, rfl⟩ := hmem ha
    obtain ⟨y, rfl⟩ := hmem hb'
    exact congrArg d (Subtype.ext ((hd x).symm.trans (hab.trans (hd y))))
  · intro x hx
    exact ⟨d ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩, hd ⟨x, hx⟩⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := hmem hz
    exact hb x

private def gaussArchimedeanPhase (ψ : AddChar (Adeles K) Circle) (x : K) : ℂ :=
  ∏ v : InfinitePlace K,
    Circle.coeHom (ψ (infiniteAdditiveInclusion K v (algebraMap K (InfiniteCompletion K v) x)))

private theorem gaussArchimedeanPhase_eq {ψ : AddChar (Adeles K) Circle}
    {S : Finset (FinitePlace K)} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    {X c d e : R[S]} (hc : c ≠ 0)
    (hde : Ideal.Quotient.mk (Ideal.span {c}) d = Ideal.Quotient.mk (Ideal.span {c}) e)
    (hd : ∀ v ∈ S, ψ (finiteAdditiveInclusion K v
      (algebraMap K (FiniteCompletion K v) ((X : K) * (d : K) / (c : K)))) = 1)
    (he : ∀ v ∈ S, ψ (finiteAdditiveInclusion K v
      (algebraMap K (FiniteCompletion K v) ((X : K) * (e : K) / (c : K)))) = 1) :
    gaussArchimedeanPhase ψ ((X : K) * (d : K) / (c : K)) =
      gaussArchimedeanPhase ψ ((X : K) * (e : K) / (c : K)) := by
  classical
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hde)
  have haK : (d : K) - (e : K) = (c : K) * (a : K) :=
    congrArg (fun b : R[S] => (b : K)) ha
  have harg : (X : K) * (d : K) / (c : K) - (X : K) * (e : K) / (c : K) =
      ((X * a : R[S]) : K) := by
    change _ = (X : K) * (a : K)
    rw [← sub_div, ← mul_sub, haK, mul_left_comm (X : K), mul_comm (c : K),
      mul_div_cancel_right₀ _ (coe_ne_zero hc)]
  let θ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles K) :=
    ⟨ψ, hψ.1, fun h => by
      obtain ⟨x, hx⟩ := hψ.2.2.1
      exact hx (DFunLike.congr_fun h x)⟩
  have hfin (v : FinitePlace K) :
      finiteAdditiveRestriction θ v (algebraMap K (FiniteCompletion K v)
        ((X * a : R[S]) : K)) = 1 := by
    change ψ (finiteAdditiveInclusion K v
      (algebraMap K (FiniteCompletion K v) ((X * a : R[S]) : K))) = 1
    by_cases hv : v ∈ S
    · rw [← harg, map_sub, map_sub, AddChar.map_sub_eq_div, hd v hv, he v hv, div_one]
    · simpa only [OneMemClass.coe_one, mul_one] using
        ((hψ.2.2.2 v hv _).mpr (map_mem_adicIntegers (X * a) hv)) 1
  let W := S ∪ additiveIntegralControl θ
  have hW : nonintegralPlaces (diagonal K ((X * a : R[S]) : K)).2 ⊆ W := by
    intro v hv
    by_contra hv'
    have hvS : v ∉ S := fun h => hv' (Finset.mem_union_left _ h)
    have hmem := map_mem_adicIntegers (X * a) hvS
    change v ∈ (Filter.eventually_cofinite.mp (diagonal K ((X * a : R[S]) : K)).2.2).toFinset at hv
    rw [Set.Finite.mem_toFinset] at hv
    exact hv hmem
  have hp := diagonal_additive_product θ hψ.2.1 ((X * a : R[S]) : K) W
    Finset.subset_union_right hW
  rw [Finset.prod_eq_one (fun v _ => hfin v), mul_one] at hp
  change (∏ v : InfinitePlace K, ψ (infiniteAdditiveInclusion K v
    (algebraMap K (InfiniteCompletion K v) ((X * a : R[S]) : K)))) = 1 at hp
  rw [← harg] at hp
  simp only [map_sub, AddChar.map_sub_eq_div, Finset.prod_div_distrib] at hp
  simpa only [gaussArchimedeanPhase, map_prod] using
    congrArg Circle.coeHom (div_eq_one.mp hp)

private def gaussDivisorPlaces (S : Finset (FinitePlace K)) (c : Kˣ) :
    Finset (FinitePlace K) := by
  classical
  exact (principalDivisor c).support.filter (fun v => v ∉ S ∧ 0 < principalDivisor c v)

private theorem mem_gaussDivisorPlaces {S : Finset (FinitePlace K)} {c : Kˣ}
    {v : FinitePlace K} :
    v ∈ gaussDivisorPlaces S c ↔ v ∉ S ∧ v.valuation K (c : K) < 1 := by
  classical
  rw [gaussDivisorPlaces, Finset.mem_filter, Finsupp.mem_support_iff,
    Hecke.valuation_eq_exp_neg_count v c.ne_zero, ← principalDivisor_apply,
    WithZero.exp_lt_one_iff, neg_lt_zero]
  exact ⟨And.right, fun h => ⟨ne_of_gt h.2, h⟩⟩

private theorem valuation_sUnit {S : Finset (FinitePlace K)} (a : R[S]ˣ)
    {v : FinitePlace K} (hv : v ∉ S) : v.valuation K ((a : R[S]) : K) = 1 :=
  Set.unit_valuation_eq_one (S : Set (FinitePlace K)) K
    ((Set.unitEquivUnitsInteger (S : Set (FinitePlace K)) K).symm a) hv

private theorem valuation_sub_lt_of_congruent {S : Finset (FinitePlace K)} {c d e : R[S]}
    {v : FinitePlace K} (hv : v ∉ S) (hc : v.valuation K (c : K) < 1)
    (hde : Ideal.Quotient.mk (Ideal.span {c}) d = Ideal.Quotient.mk (Ideal.span {c}) e) :
    v.valuation K ((d : K) - (e : K)) < 1 := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hde)
  have haK : (d : K) - (e : K) = (c : K) * (a : K) :=
    congrArg (fun b : R[S] => (b : K)) ha
  rw [haK, map_mul]
  exact (mul_le_of_le_one_right' (a.property v hv)).trans_lt hc

private theorem valuation_eq_one_of_residue_unit {S : Finset (FinitePlace K)} {c d : R[S]}
    {v : FinitePlace K} (hv : v ∉ S) (hc : v.valuation K (c : K) < 1)
    (hd : IsUnit (Ideal.Quotient.mk (Ideal.span {c}) d)) :
    v.valuation K (d : K) = 1 := by
  obtain ⟨z, hz⟩ := hd
  let q := Ideal.Quotient.mk (Ideal.span {c})
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
    (↑(z⁻¹) : R[S] ⧸ Ideal.span {c})
  have hq : q (d * b) = q 1 := by
    rw [map_mul, ← hz, hb, Units.mul_inv, map_one]
  have hsub := valuation_sub_lt_of_congruent hv hc hq
  have hprod : v.valuation K ((d : K) * (b : K)) = 1 := by
    rw [← map_one (v.valuation K)]
    exact (v.valuation K).map_eq_of_sub_lt (by
      simpa only [Subalgebra.coe_one, Subalgebra.coe_mul, map_one] using hsub)
  rw [map_mul] at hprod
  exact eq_one_of_one_le_mul_left (d.property v hv) (b.property v hv) hprod.ge

private def mapPlaceUnit (v : NumberFieldPlace K) : Kˣ →* (placeCompletion K v)ˣ :=
  Units.map (algebraMap K (placeCompletion K v)).toMonoidHom

private def sUnitToField {S : Finset (FinitePlace K)} : R[S]ˣ →* Kˣ :=
  Units.map (algebraMap R[S] K).toMonoidHom

private theorem gaussDivisorPlaces_mul_sUnit {S : Finset (FinitePlace K)}
    (c : Kˣ) (a : R[S]ˣ) :
    gaussDivisorPlaces S (c * sUnitToField a) = gaussDivisorPlaces S c := by
  classical
  ext v
  by_cases hv : v ∈ S
  · simp [mem_gaussDivisorPlaces, hv]
  · have hval : v.valuation K (↑(c * sUnitToField a) : K) = v.valuation K (c : K) := by
      change v.valuation K ((c : K) * ((a : R[S]) : K)) = _
      rw [map_mul, valuation_sUnit a hv, mul_one]
    rw [mem_gaussDivisorPlaces, mem_gaussDivisorPlaces, hval]

section Hilbert

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

local notation "P" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ

private theorem mapPlaceUnit_mem_finitePlaceUnits (v : FinitePlace K) {a : Kˣ}
    (ha : v.valuation K (a : K) = 1) :
    mapPlaceUnit (.inl v) a ∈ finitePlaceUnits v := by
  apply units_map_algebraMap_mem_finitePlaceUnits
  rw [NumberField.HeightOneSpectrum.adicAbv_def, ha, map_one, NNReal.coe_one]

private theorem placePairing_of_valuation_eq_one (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) {a b : Kˣ}
    (ha : v.valuation K (a : K) = 1) (hb : v.valuation K (b : K) = 1) :
    P (.inl v) (mapPlaceUnit (.inl v) a) (mapPlaceUnit (.inl v) b) = 1 := by
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
  exact finitePlaceSteinbergSymbol_units v hζ hv
    (mapPlaceUnit_mem_finitePlaceUnits v hb) (mapPlaceUnit_mem_finitePlaceUnits v ha)

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem placePairing_principalUnit_right (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (a b : Kˣ)
    (hb : v.valuation K ((b : K) - 1) < 1) :
    P (.inl v) (mapPlaceUnit (.inl v) a) (mapPlaceUnit (.inl v) b) = 1 := by
  let F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  let x : Fˣ := mapPlaceUnit (.inl v) b
  let y : Fˣ := mapPlaceUnit (.inl v) a
  have hx : discreteLocalValuation F ((x : F) - 1) < 1 := by
    rw [← (discreteLocalValuation F).vlt_one_iff]
    change ¬ (1 : F) ≤ᵥ (x : F) - 1
    rw [finitePlaceCompletion_vle_iff v, norm_one, not_le]
    change ‖algebraMap K F (b : K) - 1‖ < 1
    rw [← map_one (algebraMap K F), ← map_sub, norm_algebraMap_finitePlaceCompletion,
      NumberField.HeightOneSpectrum.adicAbv_def]
    exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr hb
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
  change finitePlaceSteinbergSymbol v hζ x y = 1
  let ζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  rw [show finitePlaceSteinbergSymbol v hζ x y =
      (rootsOfUnityEquivOfRingHom (algebraMap K F) hζ).symm
        (hilbertNormResidue ζv x y) from rfl,
    hilbertNormResidue_tame (natCast_residue_finitePlaceCompletion_ne_zero v hv) ζv x y,
    tameSymbol_principalUnit_left (discreteLocalValuation F) x y hx,
    map_one, inv_one, map_one, map_one]

private theorem restrictedLegendreSymbol_eq_of_congruent
    {S : Finset (FinitePlace K)}
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {c d e : R[S]} (hc : c ≠ 0) (hd : (d : K) ≠ 0) (he : (e : K) ≠ 0)
    (hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {c}) e))
    (hde : Ideal.Quotient.mk (Ideal.span {c}) d = Ideal.Quotient.mk (Ideal.span {c}) e) :
    kpRestrictedLegendreSymbol hζ S (Units.mk0 (c : K) (coe_ne_zero hc)) (Units.mk0 (d : K) hd) =
      kpRestrictedLegendreSymbol hζ S (Units.mk0 (c : K) (coe_ne_zero hc)) (Units.mk0 (e : K) he) := by
  classical
  let c₀ := Units.mk0 (c : K) (coe_ne_zero hc)
  let d₀ := Units.mk0 (d : K) hd
  let e₀ := Units.mk0 (e : K) he
  change (∏ v ∈ gaussDivisorPlaces S c₀, P (.inl v) (mapPlaceUnit (.inl v) c₀)
      (mapPlaceUnit (.inl v) d₀)) =
    ∏ v ∈ gaussDivisorPlaces S c₀, P (.inl v) (mapPlaceUnit (.inl v) c₀)
      (mapPlaceUnit (.inl v) e₀)
  apply Finset.prod_congr rfl
  intro v hv
  obtain ⟨hvS, hvc⟩ := mem_gaussDivisorPlaces.mp hv
  have hve := valuation_eq_one_of_residue_unit hvS hvc hunit
  have hquot : v.valuation K (↑(d₀ / e₀) - 1) < 1 := by
    rw [Units.val_div_eq_div_val]
    change v.valuation K ((d : K) / (e : K) - 1) < 1
    rw [div_sub_one he, map_div₀, hve, div_one]
    exact valuation_sub_lt_of_congruent hvS hvc hde
  have hp := placePairing_principalUnit_right hζ v (htame v hvS) c₀ (d₀ / e₀) hquot
  rw [map_div, map_div] at hp
  exact div_eq_one.mp hp

private theorem placePairing_pow_right (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    P v a (b ^ n) = 1 := by
  rw [map_pow]
  exact Subtype.ext ((mem_rootsOfUnity n _).mp (P v a b).property)

omit [NeZero n] in
private theorem mapPlaceUnit_isNthPower {S : Finset (FinitePlace K)} {u : Kˣ}
    (hu : u ∈ kpGaussLocallyNthPowers S n)
    (v : NumberFieldPlace K) (hv : Sum.elim (· ∈ S) (fun _ => True) v) :
    ∃ b : (placeCompletion K v)ˣ, b ^ n = mapPlaceUnit v u := by
  obtain ⟨hf, hi⟩ := Subgroup.mem_inf.mp hu
  rcases v with v | w
  · have hpow := Subgroup.mem_iInf.mp hf ⟨v, hv⟩
    change Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom u ∈
      unitsPow (FiniteCompletion K v) n at hpow
    obtain ⟨a, ha⟩ := mem_unitsPow.mp hpow
    let e := finitePlaceCompletionRingEquiv v
    refine ⟨Units.map e.symm.toMonoidHom a, ?_⟩
    change (Units.map e.symm.toMonoidHom a) ^ n =
      (mapPlaceUnit (.inl v) u : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ)
    rw [← map_pow (Units.map e.symm.toMonoidHom), ha]
    apply Units.ext
    apply e.injective
    change e (e.symm (algebraMap K (FiniteCompletion K v) (u : K))) =
      e (algebraMap K (placeCompletion K (.inl v)) (u : K))
    rw [RingEquiv.apply_symm_apply]
    exact (congrArg (fun A : Adeles K => A.2 v) (kpNumberFieldAdeleEquiv_diagonal (u : K))).symm
  · exact mem_unitsPow.mp (Subgroup.mem_iInf.mp hi w)

private theorem restrictedLegendreSymbol_right_sUnit {S : Finset (FinitePlace K)}
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (c : Kˣ) (hcv : ∀ v ∉ S, v.valuation K (c : K) ≤ 1) (a : kpGaussModulusUnits S n) :
    kpRestrictedLegendreSymbol hζ S c (sUnitToField a.val) = 1 := by
  classical
  let f (v : NumberFieldPlace K) := P v (mapPlaceUnit v c) (mapPlaceUnit v (sUnitToField a.val))
  let J := (gaussDivisorPlaces S c).image (Sum.inl : FinitePlace K → NumberFieldPlace K)
  have hp (v : NumberFieldPlace K) (hv : Sum.elim (· ∈ S) (fun _ => True) v) : f v = 1 := by
    obtain ⟨b, hb⟩ := mapPlaceUnit_isNthPower (u := sUnitToField a.val) a.property v hv
    change P v (mapPlaceUnit v c) (mapPlaceUnit v (sUnitToField a.val)) = 1
    rw [← hb, placePairing_pow_right]
  have hJ : Function.mulSupport f ⊆ (J : Set (NumberFieldPlace K)) := by
    intro w hw
    by_contra hwJ
    apply hw
    rcases w with v | w
    · by_cases hv : v ∈ S
      · exact hp (.inl v) hv
      · have hv' : v ∉ gaussDivisorPlaces S c :=
          fun h => hwJ (Finset.mem_image_of_mem Sum.inl h)
        have hc : v.valuation K (c : K) = 1 :=
          (hcv v hv).antisymm (le_of_not_gt (fun h => hv' (mem_gaussDivisorPlaces.mpr ⟨hv, h⟩)))
        exact placePairing_of_valuation_eq_one hζ v (htame v hv) hc (valuation_sUnit a.val hv)
    · exact hp (.inr w) trivial
  change (∏ v ∈ gaussDivisorPlaces S c, f (.inl v)) = 1
  calc
    _ = ∏ v ∈ J, f v := (Finset.prod_image Sum.inl_injective.injOn).symm
    _ = ∏ᶠ v, f v := (finprod_eq_prod_of_mulSupport_subset f hJ).symm
    _ = 1 := WeilHilbertSymbol.kpNumberFieldPlacePairing_product hζ c (sUnitToField a.val)

private theorem restrictedLegendreSymbol_mul_sUnit {S : Finset (FinitePlace K)}
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (c d : Kˣ) (hcv : ∀ v ∉ S, v.valuation K (c : K) ≤ 1)
    (hdv : ∀ v ∈ gaussDivisorPlaces S c, v.valuation K (d : K) = 1)
    (a : kpGaussModulusUnits S n) :
    kpRestrictedLegendreSymbol hζ S (c * sUnitToField a.val) (d * sUnitToField a.val) =
      kpRestrictedLegendreSymbol hζ S c d := by
  classical
  let b := sUnitToField a.val
  change (∏ v ∈ gaussDivisorPlaces S (c * b), P (.inl v) (mapPlaceUnit (.inl v) (c * b))
      (mapPlaceUnit (.inl v) (d * b))) =
    ∏ v ∈ gaussDivisorPlaces S c, P (.inl v) (mapPlaceUnit (.inl v) c) (mapPlaceUnit (.inl v) d)
  rw [gaussDivisorPlaces_mul_sUnit]
  calc
    _ = ∏ v ∈ gaussDivisorPlaces S c,
        P (.inl v) (mapPlaceUnit (.inl v) c) (mapPlaceUnit (.inl v) d) *
          P (.inl v) (mapPlaceUnit (.inl v) c) (mapPlaceUnit (.inl v) b) := by
      apply Finset.prod_congr rfl
      intro v hv
      have hvS := (mem_gaussDivisorPlaces.mp hv).1
      have hb : v.valuation K (b : K) = 1 := valuation_sUnit a.val hvS
      have hbd := placePairing_of_valuation_eq_one hζ v (htame v hvS) hb (hdv v hv)
      have hbb := placePairing_of_valuation_eq_one hζ v (htame v hvS) hb hb
      simp only [map_mul, MonoidHom.mul_apply, hbd, hbb, mul_one]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      change kpRestrictedLegendreSymbol hζ S c d * kpRestrictedLegendreSymbol hζ S c b = _
      rw [restrictedLegendreSymbol_right_sUnit hζ htame c hcv a, mul_one]
      rfl

private def gaussSymbolFactor (ε : rootsOfUnity n K →* ℂˣ)
    (S : Finset (FinitePlace K)) (c : Kˣ) (d : K) : ℂ := by
  classical
  exact if hd : d = 0 then 1
    else ((ε (kpRestrictedLegendreSymbol hζ S c (Units.mk0 d hd)) : ℂˣ) : ℂ)

private theorem gaussSymbolFactor_eq_one_of_empty (ε : rootsOfUnity n K →* ℂˣ)
    {S : Finset (FinitePlace K)} {c : Kˣ} (hc : gaussDivisorPlaces S c = ∅) (d : K) :
    gaussSymbolFactor hζ ε S c d = 1 := by
  classical
  unfold gaussSymbolFactor
  split
  · rfl
  · rename_i hd
    have h : kpRestrictedLegendreSymbol hζ S c (Units.mk0 d hd) = 1 := by
      change (∏ v ∈ gaussDivisorPlaces S c, P (.inl v) (mapPlaceUnit (.inl v) c)
        (mapPlaceUnit (.inl v) (Units.mk0 d hd))) = 1
      rw [hc, Finset.prod_empty]
    rw [h, map_one, Units.val_one]

private theorem gaussSymbolFactor_eq_of_congruent (ε : rootsOfUnity n K →* ℂˣ)
    {S : Finset (FinitePlace K)}
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {c d e : R[S]} (hc : c ≠ 0)
    (he : IsUnit (Ideal.Quotient.mk (Ideal.span {c}) e))
    (hde : Ideal.Quotient.mk (Ideal.span {c}) d = Ideal.Quotient.mk (Ideal.span {c}) e) :
    gaussSymbolFactor hζ ε S (Units.mk0 (c : K) (coe_ne_zero hc)) (d : K) =
      gaussSymbolFactor hζ ε S (Units.mk0 (c : K) (coe_ne_zero hc)) (e : K) := by
  classical
  let c₀ := Units.mk0 (c : K) (coe_ne_zero hc)
  by_cases H : (gaussDivisorPlaces S c₀).Nonempty
  · obtain ⟨v, hv⟩ := H
    obtain ⟨hvS, hvc⟩ := mem_gaussDivisorPlaces.mp hv
    have hne (x : R[S]) (hx : IsUnit (Ideal.Quotient.mk (Ideal.span {c}) x)) : (x : K) ≠ 0 := by
      have h := valuation_eq_one_of_residue_unit hvS hvc hx
      intro hx0
      rw [hx0, map_zero] at h
      exact zero_ne_one h
    have hd0 := hne d (hde.symm ▸ he)
    have he0 := hne e he
    have h := restrictedLegendreSymbol_eq_of_congruent hζ htame hc hd0 he0 he hde
    simp only [gaussSymbolFactor, dite_eq_right hd0, dite_eq_right he0, h]
  · have h := Finset.not_nonempty_iff_eq_empty.mp H
    rw [gaussSymbolFactor_eq_one_of_empty hζ ε h, gaussSymbolFactor_eq_one_of_empty hζ ε h]

private theorem gaussSymbolFactor_mul_sUnit (ε : rootsOfUnity n K →* ℂˣ)
    {S : Finset (FinitePlace K)}
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {c d : R[S]} (hc : c ≠ 0) (hd : IsUnit (Ideal.Quotient.mk (Ideal.span {c}) d))
    (a : kpGaussModulusUnits S n) :
    gaussSymbolFactor hζ ε S
        (Units.mk0 ((c * (a.val : R[S]) : R[S]) : K)
          (coe_ne_zero (mul_ne_zero hc (Units.ne_zero a.val))))
        ((d * (a.val : R[S]) : R[S]) : K) =
      gaussSymbolFactor hζ ε S (Units.mk0 (c : K) (coe_ne_zero hc)) (d : K) := by
  classical
  let c₀ := Units.mk0 (c : K) (coe_ne_zero hc)
  by_cases hd0 : (d : K) = 0
  · have hda : ((d * (a.val : R[S]) : R[S]) : K) = 0 := by
      change (d : K) * ((a.val : R[S]) : K) = 0
      rw [hd0, zero_mul]
    simp only [gaussSymbolFactor, dite_eq_left hd0, dite_eq_left hda]
  · have hda : ((d * (a.val : R[S]) : R[S]) : K) ≠ 0 :=
      mul_ne_zero hd0 (coe_ne_zero (Units.ne_zero a.val))
    let d₀ := Units.mk0 (d : K) hd0
    have hc' : Units.mk0 ((c * (a.val : R[S]) : R[S]) : K)
        (coe_ne_zero (mul_ne_zero hc (Units.ne_zero a.val))) = c₀ * sUnitToField a.val := Units.ext rfl
    have hd' : Units.mk0 ((d * (a.val : R[S]) : R[S]) : K) hda =
        d₀ * sUnitToField a.val := Units.ext rfl
    have hval (v : FinitePlace K) (hv : v ∈ gaussDivisorPlaces S c₀) :
        v.valuation K (d₀ : K) = 1 := by
      obtain ⟨hvS, hvc⟩ := mem_gaussDivisorPlaces.mp hv
      exact valuation_eq_one_of_residue_unit hvS hvc hd
    have h := restrictedLegendreSymbol_mul_sUnit hζ htame c₀ d₀ c.property hval a
    simp only [gaussSymbolFactor, dite_eq_right hd0, dite_eq_right hda, hc', hd', h, c₀, d₀]

private theorem gaussArgument_mul_sUnit {S : Finset (FinitePlace K)} (X c d : R[S])
    (a : R[S]ˣ) :
    (X : K) * ((d * (a : R[S]) : R[S]) : K) / ((c * (a : R[S]) : R[S]) : K) =
      (X : K) * (d : K) / (c : K) := by
  change (X : K) * ((d : K) * ((a : R[S]) : K)) / ((c : K) * ((a : R[S]) : K)) = _
  rw [← mul_assoc, mul_div_mul_right _ _ (coe_ne_zero (Units.ne_zero a))]

private theorem gaussSum_eq_mul_sUnit (ε : rootsOfUnity n K →* ℂˣ)
    {ψ : AddChar (Adeles K) Circle} {S : Finset (FinitePlace K)}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (X c : R[S]) (hc : c ≠ 0) (a : kpGaussModulusUnits S n) {T T' : Finset R[S]}
    (hT : IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c T)
    (hT' : IsKPRestrictedGaussRepresentativeSet ψ S (X : K) (c * (a.val : R[S])) T') :
    kpRestrictedGaussSum hζ ε ψ S (X : K) c hc T =
      kpRestrictedGaussSum hζ ε ψ S (X : K) (c * (a.val : R[S]))
        (mul_ne_zero hc (Units.ne_zero a.val)) T' := by
  classical
  let c' : R[S] := c * (a.val : R[S])
  have hc' : c' ≠ 0 := mul_ne_zero hc (Units.ne_zero a.val)
  let c₀ := Units.mk0 (c : K) (coe_ne_zero hc)
  let c₁ := Units.mk0 (c' : K) (coe_ne_zero hc')
  let q := Ideal.Quotient.mk (Ideal.span {c'})
  have hI : Ideal.span {c'} = Ideal.span {c} := Ideal.span_singleton_mul_right_unit a.val.isUnit c
  have hTq : Set.BijOn q (T : Set R[S]) {x | IsUnit x} := by
    change Set.BijOn (Ideal.Quotient.mk (Ideal.span {c'})) (T : Set R[S]) {x | IsUnit x}
    rw [hI]
    exact hT.1
  have hscale : Set.BijOn (fun d => q (d * (a.val : R[S]))) (T : Set R[S]) {x | IsUnit x} := by
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      change IsUnit (q (d * (a.val : R[S])))
      rw [map_mul]
      exact (hTq.mapsTo hd).mul (a.val.isUnit.map q)
    · intro d hd e he h
      apply hTq.injOn hd he
      exact (a.val.isUnit.map q).mul_left_inj.mp (by simpa only [map_mul] using h)
    · intro y hy
      have h : IsUnit (y * q (↑(a.val⁻¹) : R[S])) := hy.mul ((a.val⁻¹).isUnit.map q)
      obtain ⟨d, hd, hq⟩ := hTq.surjOn h
      refine ⟨d, hd, ?_⟩
      change q (d * (a.val : R[S])) = y
      rw [map_mul, hq, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
  have hlift (d : R[S]) (hd : d ∈ T) : ∃ e ∈ T', q e = q (d * (a.val : R[S])) :=
    hT'.1.surjOn (hscale.mapsTo hd)
  choose e he hqe using hlift
  change (∑ d ∈ T, gaussSymbolFactor hζ ε S c₀ (d : K) *
      gaussArchimedeanPhase ψ ((X : K) * (d : K) / (c : K))) =
    ∑ d ∈ T', gaussSymbolFactor hζ ε S c₁ (d : K) *
      gaussArchimedeanPhase ψ ((X : K) * (d : K) / (c' : K))
  refine Finset.sum_bij e he ?_ ?_ ?_
  · intro d hd b hb h
    exact hscale.injOn hd hb ((hqe d hd).symm.trans ((congrArg q h).trans (hqe b hb)))
  · intro b hb
    obtain ⟨d, hd, hqd⟩ := hscale.surjOn (hT'.1.mapsTo hb)
    exact ⟨d, hd, hT'.1.injOn (he d hd) hb ((hqe d hd).trans hqd)⟩
  · intro d hd
    let d' : R[S] := d * (a.val : R[S])
    have hq : q d' = q (e d hd) := (hqe d hd).symm
    have heunit : IsUnit (q (e d hd)) := hT'.1.mapsTo (he d hd)
    have hscaled := gaussSymbolFactor_mul_sUnit hζ ε htame hc (hT.1.mapsTo hd) a
    have hsymbol := gaussSymbolFactor_eq_of_congruent hζ ε htame hc' heunit hq
    have harg : (X : K) * (d' : K) / (c' : K) = (X : K) * (d : K) / (c : K) :=
      gaussArgument_mul_sUnit X c d a.val
    have hbound (v : FinitePlace K) (hv : v ∈ S) : ψ (finiteAdditiveInclusion K v
        (algebraMap K (FiniteCompletion K v) ((X : K) * (d' : K) / (c' : K)))) = 1 := by
      rw [harg]
      simpa only [OneMemClass.coe_one, mul_one] using hT.2 d hd v hv 1
    have hphase := gaussArchimedeanPhase_eq hψ (X := X) hc' hq hbound
      (fun v hv => by simpa only [OneMemClass.coe_one, mul_one] using hT'.2 (e d hd) (he d hd) v hv 1)
    exact congrArg₂ (· * ·) (hscaled.symm.trans hsymbol)
      ((congrArg (gaussArchimedeanPhase ψ) harg.symm).trans hphase)

end Hilbert

/-- Bounded representatives exist, and the rank-two restricted Gauss sum is independent of
    their choice and invariant under the prescribed changes by `S`-units. -/
theorem kpRankTwoGaussSumWellDefined : KPRankTwoGaussSumWellDefinedStatement.{u} := by
  intro K _ _ _ n _ hζ S htame ε ψ hψ X c hc
  refine ⟨exists_representativeSet ψ hψ.1 S (X : K) c hc, ?_⟩
  intro a T T' c' hT hT'
  exact gaussSum_eq_mul_sUnit hζ ε hψ htame X c hc a hT hT'

end Langlands.KazhdanPatterson
