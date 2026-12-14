import Langlands.Covering.KazhdanPatterson.KPFixedCentreAdelicOrbit

/-! # Compact sets of representatives for supported adelic orbital integrands -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Langlands.KazhdanPatterson

open Global TraceFormula BaseChange JacquetLanglands KTheory NumberField IsDedekindDomain
open AdelicBlockDeterminantCharacter MeasureTheory QuotientIntegration Filter
open scoped Classical RestrictedProduct
open private normalize scalarSection from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

private theorem compact_box_bound {ι : Type} {L : ι → Type} [∀ i, TopologicalSpace (L i)]
    (U W : ∀ i, Set (L i)) (hW : ∀ i, IsOpen (W i)) (h : ∀ᶠ i in cofinite, U i ⊆ W i)
    {C : Set (Πʳ i, [L i, U i])} (hC : IsCompact C) :
    ∃ S : Finset ι, ∀ x ∈ C, ∀ i ∉ S, x i ∈ W i := by
  let B (S : Finset ι) (i : ι) := if i ∈ S then Set.univ else W i
  let D (S : Finset ι) := RestrictedProduct.coordinateBox (A := U) (B S)
  have ho (S : Finset ι) : IsOpen (D S) := by
    apply RestrictedProduct.isOpen_coordinateBox
    · intro i
      unfold B
      split
      · exact isOpen_univ
      · exact hW i
    · filter_upwards [h] with i hi
      unfold B
      split
      · exact Set.subset_univ _
      · exact hi
  have hu : C ⊆ ⋃ S, D S := by
    intro x _
    have he : ∀ᶠ i in cofinite, x i ∈ W i := by
      filter_upwards [h, x.property] with i hi hx using hi hx
    let F := (Filter.eventually_cofinite.mp he).toFinset
    refine Set.mem_iUnion.mpr ⟨F, fun i => ?_⟩
    unfold B
    split
    · exact Set.mem_univ _
    · rename_i hi
      by_contra hn
      exact hi (by simpa [F] using hn)
  obtain ⟨T, ht⟩ := hC.elim_finite_subcover D ho hu
  refine ⟨T.biUnion id, fun x hx i hi => ?_⟩
  obtain ⟨S, hS⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hs, hxs⟩ := Set.mem_iUnion.mp hS
  have his : i ∉ S := fun h => hi (Finset.mem_biUnion.mpr ⟨S, hs, h⟩)
  simpa [B, his] using hxs i

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun v : V => GeneralLinear r (KTheory.placeCompletion K v)
local notation "G" => AdelicGL.determinantNormOne K r
local notation "Ψ" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "U" => adelicTameLinearLevel O (kpNumberFieldTamePlaces 1) r
local notation "W" => fun v : V => GeneralLinearGroup.integralSubgroup (Fin r) (O v)
local notation "E" => kpAdelicGLEval r

/-- A compact family is uniformly integral away from finitely many places. -/
theorem kpOrbit_uniform_integral {C : Set (AdelicGL K r)} (hC : IsCompact C) :
    ∃ S : Finset V, ∀ g ∈ C, ∀ v ∉ S, E v g ∈ W v := by
  have h : ∀ᶠ v in cofinite, (U v : Set (L v)) ⊆ W v := by
    filter_upwards [eventually_adelicTameLinearLevel_eq (K := K) 1 r] with v hv
    rw [hv]
  obtain ⟨S, hS⟩ := compact_box_bound (fun v => (U v : Set (L v))) (fun v => W v)
    (fun v => GeneralLinearGroup.isOpen_integralSubgroup (Fin r) (O v)
      (isOpen_kpNumberFieldIntegralRings v)) h (hC.image (Ψ).symm.continuous)
  refine ⟨S, fun g hg v hv => ?_⟩
  have hm := hS _ ⟨g, hg, rfl⟩ v hv
  rw [← kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r v g]
  exact hm

variable (S : Finset (KTheory.NumberFieldPlace K)) (hr : r ≠ 0)
local notation "I" => kpOrbitInsert (K := K) (r := r) S
local notation "N" => kpOrbitNormalize (K := K) hr

/-- Replace the selected coordinates by identities. -/
def kpOrbitErase (x : AdelicGL K r) : AdelicGL K r :=
  (I (fun i => E i.val x))⁻¹ * x

theorem kpOrbitErase_eval (x : AdelicGL K r) (v : V) :
    E v (kpOrbitErase S x) = if v ∈ S then 1 else E v x := by
  rw [kpOrbitErase, map_mul, map_inv, kpOrbitInsert_eval]
  by_cases hv : v ∈ S <;> simp [hv]

theorem continuous_kpOrbitErase : Continuous (kpOrbitErase (r := r) S) := by
  apply Continuous.mul _ continuous_id
  apply Continuous.inv
  refine (I).continuous.comp (f := fun x : AdelicGL K r => fun i : S => E i.val x) ?_
  apply continuous_pi
  intro i
  have hc := (RestrictedProduct.continuous_eval i.val).comp (Ψ).symm.continuous
  exact hc.congr fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r _ g

private theorem normalize_self (x : AdelicGL.determinantNormOne K r) : N x.val = x := by
  apply Subtype.ext
  change (scalarSection (determinantNorm K r x.val))⁻¹ * x.val = x.val
  have hx : determinantNorm K r x.val = 1 := x.property
  rw [hx, map_one, inv_one, one_mul]

variable (δ : AdelicGL.determinantNormOne K r)
local notation "A" => twistedCentralizer (MonoidHom.id G) δ

/-- A compact subset of the orbit quotient can be covered, for every large
set of places, by representatives having an integral compact tail. -/
theorem kpAdelicOrbitTail_of_isCompact [LocallyCompactSpace G] [T2Space G]
    {C : Set (LeftQuotient A)} (hC : IsCompact C) :
    ∃ S₀ : Finset V, ∀ S : Finset V, S₀ ⊆ S → ∃ B : Set (AdelicGL K r),
      IsCompact B ∧ (∀ b ∈ B, ∀ v ∈ S, E v b = 1) ∧ (∀ b ∈ B, ∀ v ∉ S, E v b ∈ W v) ∧
      C ⊆ kpAdelicOrbitTail S hr δ B := by
  have hA : IsClosed (A : Set G) := by
    change IsClosed {g : G | g⁻¹ * δ * g = δ}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  obtain ⟨Z, hZ, rfl⟩ := leftQuotient_exists_isCompact_image A hA hC
  obtain ⟨T, ht⟩ := kpOrbit_uniform_integral (hZ.image continuous_subtype_val)
  refine ⟨T, fun R hR => ⟨_, ((hZ.image continuous_subtype_val).image (continuous_kpOrbitErase R)),
    ?_, ?_, ?_⟩⟩
  · rintro _ ⟨x, _, rfl⟩ v hv
    rw [kpOrbitErase_eval, ite_eq_left hv]
  · rintro _ ⟨x, hx, rfl⟩ v hv
    rw [kpOrbitErase_eval, ite_eq_right hv]
    exact ht x hx v (fun h => hv (hR h))
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, fun i => E i.val x.val, ?_⟩
    change leftQuotientMap A (N (kpOrbitInsert R (fun i => E i.val x.val)) * N (kpOrbitErase R x.val)) = _
    rw [← map_mul, kpOrbitErase, mul_inv_cancel_left, normalize_self]

end Langlands.KazhdanPatterson
