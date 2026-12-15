import Langlands.Representation.Classification.SpehPairSwap

/-!
# Irreducibility of a product of two Speh representations

Let `S` and `S'` be Langlands heads of the Speh multisegments of segments `Γ`, `Γ'` with
centers `c' ≤ c`. If the product `S × S'` is isomorphic to the reversed product `S' × S`,
then `S × S'` is irreducible.
-/

noncomputable section

namespace Langlands.Classification.SpehPair

open _root_.CategoryTheory GeneralLinear PadicField.TopologicalData SegmentCenter

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

set_option maxHeartbeats 1000000 in
/-- A product of two Speh representations, the first of larger or equal center, that is
isomorphic to the reversed product is irreducible. -/
theorem prod_isIrreducible_of_reverseEquiv {Γ Γ' : T.Segment.{max uF uV, uF}}
    {γ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ.degree F.Carrier)}
    {γ' : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Γ'.degree F.Carrier)}
    (hγ : T.IsSegmentHead Γ γ) (hγ' : T.IsSegmentHead Γ' γ')
    {c c' : ℝ} (hc : HasCenter Γ c) (hc' : HasCenter Γ' c') (hcc : c' ≤ c)
    {k k' : ℕ} (hk : 0 < k) (hk' : 0 < k') {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    {S : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier)}
    {S' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier)}
    (hS : (spehSegmentMultisegment Γ k).IsLanglandsHead S)
    (hS' : (spehSegmentMultisegment Γ' k').IsLanglandsHead S')
    (e : letI := T.topology
      letI := T.generalLinearTopologicalGroup (n₁ + n₂)
      (T.normalizedProductInduced (Shahidi.twoBlocks n₁ n₂ h₁ h₂).reverse
        (fun i => (Parabolic.pairSmoothFamily T S S' i.rev).representation)).Equiv
        (prod T h₁ h₂ S S').representation) :
    letI := T.topology
    (prod T h₁ h₂ S S').IsIrreducible := by
  let := T.topology
  have hSi : S.IsIrreducible := by
    obtain ⟨_, _, _, _, hhead⟩ := hS
    exact hhead.1
  have hS'i : S'.IsIrreducible := by
    obtain ⟨_, _, _, _, hhead⟩ := hS'
    exact hhead.1
  have hn : 0 < n₁ + n₂ := by omega
  obtain ⟨D, hDo, hDh, hDm, q, hq⟩ :=
    isStandardQuotient_prod hγ hγ' hc hc' hcc hk hk' h₁ h₂ hS hS'
  obtain ⟨E, hEo, hEh, hEm, hE1⟩ := exists_merged_headOccursOnce hn D hDh
  obtain ⟨iso⟩ := orderedSegmentHeadProductIndependence.{uF, uV} F T (n₁ + n₂) E D
    hEo hDo hEh hDh hEm
  obtain ⟨L, -, -, hL⟩ := orderedMultisegmentHeadExistence.{uF, uV} F T (n₁ + n₂) E hEo hEh
  have : Nontrivial (prod T h₁ h₂ S S') :=
    prod_nontrivial (T := T) h₁ h₂ (nontrivial_of_isIrreducible hSi)
      (nontrivial_of_isIrreducible hS'i)
  refine isIrreducible_of_headOccursOnce hL hE1 (iso.hom ≫ q) ?_
    (prod_hasFiniteLength h₁ h₂ hSi hS'i) ?_
  · rw [SmoothRep.hom_comp]
    exact hq.comp (SmoothRep.equivOfIso iso).surjective
  · intro S0 hS0 j hj
    obtain ⟨r, hr⟩ := exists_surjective_reverse_of_injective T hn
      (Shahidi.twoBlocks n₁ n₂ h₁ h₂) (Parabolic.pairSmoothFamily T S S')
      (fun i => match i with
        | 0 => hSi
        | 1 => hS'i) S0 hS0 (SmoothRep.hom j) hj
    exact ⟨SmoothRep.ofHom (r.comp e.symm.toIntertwiningMap),
      hr.comp e.symm.toLinearEquiv.surjective⟩

end Langlands.Classification.SpehPair
