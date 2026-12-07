import Langlands.Representation.NormalizedIntertwining.AdjacentStripHolomorphy
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions
import Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphismReductionProof

/-! # Normalized operators for square-integrable blocks above `-1` -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private theorem bijective_of_comp_comp {α β γ δ : Type*} {f : α → β} {g : β → γ} {h : γ → δ}
    (hgf : Function.Bijective (g ∘ f)) (hhg : Function.Bijective (h ∘ g)) :
    Function.Bijective f := by
  have hg : Function.Injective g := hhg.injective.of_comp
  refine ⟨hgf.injective.of_comp, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hgf.surjective (g y)
  exact ⟨x, hg hx⟩

set_option maxHeartbeats 1000000 in
/-- If the regular value of `N(σ'σ, π, ·)` at `s` vanishes, so does the composite of the
regular values of `N(σ, π, ·)` at `s` and `N(σ', σπ, ·)` at `σs`, by the cocycle relation. -/
private theorem comp_value_eq_zero_of_value_eq_zero
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ σ' : Equiv.Perm (Fin B.length)}
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    {P₃ : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ))}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    (hP₃ : IsNormalizedPresentation F ψ ν (σ' * σ) π P₃)
    {s : Fin B.length → ℂ} (hs₁ : P₁.IsRegularAt s)
    (hsQ : Q.IsRegularAt (permutedParameter σ s)) (hs₃ : P₃.IsRegularAt s)
    (hz : P₃.value s = 0) (x) :
    Q.value (permutedParameter σ s) (P₁.value s x) = 0 := by
  have hc := value_eq_comp_of_normalized hcoc hπ hP₁ hQ hP₃ hs₁ hsQ hs₃
  have h : (Q.value (permutedParameter σ s)).comp (P₁.value s) = 0 := hc ▸ hz
  exact congrArg (fun Z => Z x) h

set_option maxHeartbeats 800000 in
/-- If the normalized operators for `σ⁻¹` at `σs` and for `σ` at `σ⁻¹σs` are holomorphic,
then every value of `N(σ, π, s)` is bijective: by the cocycle relation, the composites of
consecutive values are values of the identity operator, hence bijective. -/
theorem normalizedValue_bijective_of_inverse_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (h₁ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ s))
    (h₂ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (permutedShape B σ) σ⁻¹) σ
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s)))
    (A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s))
    (hA : IsNormalizedValue F ψ ν σ π s A) : Function.Bijective A := by
  obtain ⟨P, hP, hPreg, rfl⟩ := hA
  obtain ⟨Q, hQ, hQreg⟩ := h₁
  obtain ⟨R, hR, hRreg⟩ := h₂
  have hunn := unnormalizedPresentationExistence_proof.{uF, uV}
  have hπσ (k : Fin (permutedShape B σ).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (permutedBlocks σ π k).representation ∧
        (permutedBlocks σ π k).IsAdmissible :=
    hπ (σ⁻¹ k)
  have hb₁ := bijective_comp_of_product_eq_one hcoc hunn hπ (inv_mul_cancel σ) hP hQ hPreg hQreg
  have hb₂ := bijective_comp_of_product_eq_one (B := permutedShape B σ) hcoc hunn hπσ
    (mul_inv_cancel σ) hQ hR hQreg hRreg
  exact bijective_of_comp_comp (f := P.value s) (g := Q.value (permutedParameter σ s))
    (h := R.value (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s)))
    hb₁ hb₂

set_option maxHeartbeats 800000 in
/-- MW §I.1 (2) extended to square-integrable blocks: for irreducible admissible
unitarizable square-integrable blocks, `N(σ, π, ·)` is holomorphic at `s` when
`-1 < Re(s_a - s_b)` for every inversion `(a, b)` of `σ`. The proof assumes the
normalized cocycle relation and tempered holomorphy on the closed positive chamber. -/
theorem normalizedHolomorphic_of_neg_one_lt
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        IsUnitarizable (π k).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π k).representation)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, -1 < (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt F ψ ν σ π s :=
  normalized_holomorphic_of_adjacent hcoc unnormalizedPresentationExistence_proof.{uF, uV}
    inversionPairFactorsExistence.{uF, uV}
    (fun ρ => letI := F.canonicalTopologicalData.topology
      IsUnitarizable ρ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable ρ.representation)
    (fun x => -1 < x)
    (fun π hπ _ _ hij s hs => adjacentSwap_normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν
      π hπ hij s hs)
    π hπ σ s hs

set_option maxHeartbeats 800000 in
/-- For irreducible admissible unitarizable square-integrable blocks, every value of
`N(σ, π, s)` is bijective when `|Re(s_a - s_b)| < 1` for every inversion `(a, b)` of `σ`. -/
theorem normalizedValue_bijective_of_abs_lt_one
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        IsUnitarizable (π k).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π k).representation)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, |(s ij.1 - s ij.2).re| < 1)
    (A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s))
    (hA : IsNormalizedValue F ψ ν σ π s A) : Function.Bijective A := by
  refine normalizedValue_bijective_of_inverse_holomorphic hcoc ψ ν π
    (fun k => ⟨(hπ k).1, (hπ k).2.1⟩) σ s ?_ ?_ A hA
  · refine normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν (permutedBlocks σ π)
      (fun k => hπ (σ⁻¹ k)) σ⁻¹ _ fun ij hij => ?_
    have key (x y : Fin B.length) (hxy : x < y) (hinv : σ⁻¹ y < σ⁻¹ x) :
        -1 < (s (σ⁻¹ x) - s (σ⁻¹ y)).re := by
      have hmem : (σ⁻¹ y, σ⁻¹ x) ∈ permutationInversions B.length σ := by
        rw [mem_permutationInversions_iff]
        refine ⟨hinv, ?_⟩
        simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using hxy
      have h := (abs_lt.mp (hs _ hmem)).2
      rw [show s (σ⁻¹ x) - s (σ⁻¹ y) = -(s (σ⁻¹ y) - s (σ⁻¹ x)) by ring, Complex.neg_re]
      linarith
    have hij' := (mem_permutationInversions_iff _ _ _).mp hij
    exact key ij.1 ij.2 hij'.1 hij'.2
  · refine normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν
      (B := permutedShape (permutedShape B σ) σ⁻¹)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (fun k => hπ (σ⁻¹ (σ⁻¹⁻¹ k))) σ
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s))
      fun ij hij => ?_
    have key (x y : Fin B.length) (hxy : (x, y) ∈ permutationInversions B.length σ) :
        -1 < (s (σ⁻¹ (σ⁻¹⁻¹ x)) - s (σ⁻¹ (σ⁻¹⁻¹ y))).re := by
      simp only [inv_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      exact (abs_lt.mp (hs _ hxy)).1
    exact key ij.1 ij.2 hij

set_option maxHeartbeats 1600000 in
/-- For irreducible admissible unitarizable square-integrable blocks and a parameter with
`-1 < Re(s_a - s_b)` for all `a < b`, every value of `N(σ, π, s)` is nonzero. The proof
sorts `s` by decreasing real parts with a permutation `v`. Then `N(v, π, s)` is bijective,
and the remaining operator `N(σ v⁻¹, vπ, vs)` lies in the closed positive chamber, where
tempered values are nonzero. -/
theorem normalizedValue_ne_zero_of_neg_one_lt
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        IsUnitarizable (π k).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π k).representation)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ a b : Fin B.length, a < b → -1 < (s a - s b).re)
    (A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s))
    (hA : IsNormalizedValue F ψ ν σ π s A) : A ≠ 0 := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let u := Tuple.sort (fun a => -(s a).re)
  have hmono : Monotone ((fun a => -(s a).re) ∘ u) := Tuple.monotone_sort _
  have hanti (a b : Fin B.length) (hab : a ≤ b) : (s (u b)).re ≤ (s (u a)).re := by
    have h := hmono hab
    simp only [Function.comp_apply, neg_le_neg_iff] at h
    exact h
  let v := u⁻¹
  have hvinv : ∀ ij ∈ permutationInversions B.length v, |(s ij.1 - s ij.2).re| < 1 := by
    intro ij hij
    rw [mem_permutationInversions_iff] at hij
    obtain ⟨hlt, hinv⟩ := hij
    have hle := hanti _ _ hinv.le
    simp only [v, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hle
    rw [abs_lt]
    refine ⟨hs _ _ hlt, ?_⟩
    rw [Complex.sub_re]
    linarith
  have htempπ (k : Fin B.length) :
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        T.IsTempered (π k).representation :=
    ⟨(hπ k).1, (hπ k).2.1, Unramified.isTempered_of_isSquareIntegrable F T (hπ k).2.2.2⟩
  have hirr (k : Fin B.length) :
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible :=
    ⟨(hπ k).1, (hπ k).2.1⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, τ * v = σ := ⟨σ * v⁻¹, inv_mul_cancel_right σ v⟩
  obtain ⟨P₃, hP₃, hP₃reg, rfl⟩ := hA
  obtain ⟨P₁, hP₁, hP₁reg⟩ := normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν π hπ v s
    fun ij hij => (abs_lt.mp (hvinv ij hij)).1
  have hbij := normalizedValue_bijective_of_abs_lt_one hcoc htemp ψ ν π hπ v s hvinv _
    ⟨P₁, hP₁, hP₁reg, rfl⟩
  obtain ⟨⟨Q, hQ, hQreg⟩, hQne⟩ := htemp p F ψ ν N (permutedShape B v) (permutedBlocks v π)
    (fun k => htempπ (v⁻¹ k)) τ (permutedParameter v s) fun ij hij => by
      have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
      change 0 ≤ (s (v⁻¹ ij.1) - s (v⁻¹ ij.2)).re
      simp only [v, inv_inv, Complex.sub_re, sub_nonneg]
      exact hanti _ _ hlt.le
  intro hzero
  apply hQne _ ⟨Q, hQ, hQreg, rfl⟩
  refine DFunLike.ext _ _ fun y => ?_
  obtain ⟨x, rfl⟩ := hbij.surjective y
  exact comp_value_eq_zero_of_value_eq_zero hcoc hirr hP₁ hQ hP₃ hP₁reg hQreg hP₃reg hzero x

end Langlands.NormalizedIntertwining
