import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictEqualReduction

/-! # Tempered nonvanishing from length-additive composition -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

private theorem inversionCount_mul_of_subset {m : ℕ} (u v : Equiv.Perm (Fin m))
    (h : permutationInversions m v ⊆ permutationInversions m (u * v)) :
    permutationInversionCount m (u * v) =
      permutationInversionCount m u + permutationInversionCount m v := by
  let e := (permutationOnPairs v.symm).toEmbedding
  have horder (p) (hp : p ∈ permutationInversions m u) : v.symm p.1 < v.symm p.2 := by
    obtain ⟨hp₁, hp₂⟩ := (mem_permutationInversions_iff m u p).mp hp
    by_contra! hle
    have hlt : v.symm p.2 < v.symm p.1 :=
      lt_of_le_of_ne hle (v.symm.injective.ne hp₁.ne.symm)
    have hv : (v.symm p.2, v.symm p.1) ∈ permutationInversions m v :=
      (mem_permutationInversions_iff m v _).mpr ⟨hlt, by simpa using hp₁⟩
    have hu := ((mem_permutationInversions_iff m (u * v) _).mp (h hv)).2
    exact hp₂.not_gt (by simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hu)
  have hdis : Disjoint (permutationInversions m v) ((permutationInversions m u).map e) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hmem
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hmem
    have hv := ((mem_permutationInversions_iff m v _).mp hp).2
    have hu := ((mem_permutationInversions_iff m u _).mp hq).1
    change v (v.symm q.2) < v (v.symm q.1) at hv
    simp only [Equiv.apply_symm_apply] at hv
    exact hu.not_gt hv
  have hunion : permutationInversions m (u * v) =
      permutationInversions m v ∪ (permutationInversions m u).map e := by
    ext p
    rw [Finset.mem_union]
    constructor
    · intro hp
      obtain ⟨hp₁, hp₂⟩ := (mem_permutationInversions_iff m (u * v) p).mp hp
      by_cases hv : v p.2 < v p.1
      · exact Or.inl ((mem_permutationInversions_iff m v p).mpr ⟨hp₁, hv⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨(v p.1, v p.2),
          (mem_permutationInversions_iff m u _).mpr
            ⟨lt_of_le_of_ne (le_of_not_gt hv) (v.injective.ne hp₁.ne), hp₂⟩, by
              change (v.symm (v p.1), v.symm (v p.2)) = p
              simp⟩)
    · rintro (hp | hp)
      · exact h hp
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        apply (mem_permutationInversions_iff m (u * v) _).mpr
        refine ⟨horder q hq, ?_⟩
        change u (v (v.symm q.2)) < u (v (v.symm q.1))
        simpa only [Equiv.apply_symm_apply] using
          ((mem_permutationInversions_iff m u q).mp hq).2
  simp only [permutationInversionCount_eq_card_permutationInversions]
  rw [hunion, Finset.card_union_of_disjoint hdis, Finset.card_map, add_comm]

private theorem inversionCount_mul_of_eq_rev {m : ℕ} (u v : Equiv.Perm (Fin m))
    (h : u * v = Fin.revPerm) :
    permutationInversionCount m (u * v) =
      permutationInversionCount m u + permutationInversionCount m v := by
  apply inversionCount_mul_of_subset
  intro p hp
  rw [h]
  refine (mem_permutationInversions_iff m _ p).mpr ⟨
    ((mem_permutationInversions_iff m v p).mp hp).1, ?_⟩
  exact Fin.rev_lt_rev.mpr ((mem_permutationInversions_iff m v p).mp hp).1

private theorem sortNeg_mul_lengthAdditive {m : ℕ} (σ : Equiv.Perm (Fin m))
    (s : Fin m → ℂ)
    (hs : ∀ ij ∈ permutationInversions m σ, 0 ≤ (s ij.1 - s ij.2).re) :
    let τ := Tuple.sort (fun i => -(s i).re)
    permutationInversionCount m (σ * τ) =
      permutationInversionCount m σ + permutationInversionCount m τ := by
  intro τ
  apply inversionCount_mul_of_subset
  intro ij hij
  obtain ⟨hlt, hτ⟩ := (mem_permutationInversions_iff m τ ij).mp hij
  have hsort := (Tuple.eq_sort_iff (f := fun i => -(s i).re) (σ := τ)).mp rfl
  have hgap : (s (τ ij.2)).re < (s (τ ij.1)).re := by
    apply lt_of_le_of_ne (neg_le_neg_iff.mp (hsort.1 hlt.le))
    intro heq
    apply hτ.not_gt
    exact hsort.2 _ _ hlt (congrArg Neg.neg heq.symm)
  apply (mem_permutationInversions_iff m (σ * τ) ij).mpr
  refine ⟨hlt, lt_of_not_ge ?_⟩
  intro hc
  have hne : σ (τ ij.1) ≠ σ (τ ij.2) := σ.injective.ne hτ.ne.symm
  have hab : (τ ij.2, τ ij.1) ∈ permutationInversions m σ :=
    (mem_permutationInversions_iff m σ _).mpr ⟨hτ, lt_of_le_of_ne hc hne⟩
  have hge := hs _ hab
  rw [Complex.sub_re, sub_nonneg] at hge
  exact hgap.not_ge hge

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem valueHolomorphic_iff {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    IsNormalizedHolomorphicAt S a σ π s ↔ ∃ A, IsNormalizedValue S a σ π s A := by
  constructor
  · rintro ⟨P, hP, hs⟩
    exact ⟨P.value s, P, hP, hs, rfl⟩
  · rintro ⟨_, P, hP, hs, _⟩
    exact ⟨P, hP, hs⟩

set_option maxHeartbeats 600000 in
private theorem normalizedValue_ne_zero_of_longest_lengthAdditive
    (hmul : TemperedLengthAdditiveValueComposition S)
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i))
    (hhol : NormalizedHolomorphicOnReorderings S a π)
    (hlong : ∀ (ρ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      Antitone (fun i => (s i).re) →
        ∀ A, IsNormalizedValue S a (B := permutedShape B ρ) Fin.revPerm
          (permutedBlocks ρ π) s A → A ≠ 0)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re)
    (A) (hA : IsNormalizedValue S a σ π s A) : A ≠ 0 := by
  intro hzero
  subst A
  let τ := Tuple.sort (fun i => -(s i).re)
  let π₀ := permutedBlocks τ⁻¹ π
  let t := permutedParameter (B := B) τ⁻¹ s
  let ν := (Fin.revPerm : Equiv.Perm (Fin B.length)) * (σ * τ)⁻¹
  have ht : Antitone (fun i => (t i).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(s i).re) hij)
  have htCone (w : Equiv.Perm (Fin B.length)) (ij) (hij : ij ∈ permutationInversions B.length w) :
      0 ≤ (t ij.1 - t ij.2).re := by
    rw [Complex.sub_re, sub_nonneg]
    exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le
  obtain ⟨C, hC⟩ := (valueHolomorphic_iff (S := S) (a := a)
    (B := permutedShape B τ⁻¹) (π := π₀) τ t).mp (hhol τ⁻¹ τ t (htCone τ))
  obtain ⟨D, hD⟩ := (valueHolomorphic_iff (S := S) (a := a)
    (B := permutedShape B τ⁻¹) (π := π₀) (σ * τ) t).mp
    (hhol τ⁻¹ (σ * τ) t (htCone (σ * τ)))
  have hprod : ν * (σ * τ) = Fin.revPerm := by simp [ν, mul_assoc]
  have hlen := inversionCount_mul_of_eq_rev ν (σ * τ) hprod
  have hnCone (ij) (hij : ij ∈ permutationInversions B.length ν) :
      0 ≤ (permutedParameter (B := B) (σ * τ) t ij.1 -
        permutedParameter (B := B) (σ * τ) t ij.2).re := by
    apply htCone (ν * (σ * τ)) (permutationOnPairs (σ * τ).symm ij)
    rw [(permutationInversions_mul_of_length_additive ν (σ * τ) hlen).1]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ij, hij, rfl⟩)
  obtain ⟨E, hE⟩ := (valueHolomorphic_iff (S := S) (a := a)
    (B := permutedShape B ((σ * τ) * τ⁻¹)) (π := permutedBlocks ((σ * τ) * τ⁻¹) π) ν _).mp
    (hhol ((σ * τ) * τ⁻¹) ν (permutedParameter (B := B) (σ * τ) t) hnCone)
  obtain ⟨W, hW⟩ := (valueHolomorphic_iff (S := S) (a := a)
    (B := permutedShape B τ⁻¹) (π := π₀) Fin.revPerm t).mp
    (hhol τ⁻¹ Fin.revPerm t (htCone Fin.revPerm))
  have hπ₀ : ∀ i, (π₀ i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π₀ i) :=
    fun i => hπ (τ i)
  have hzeroσ : IsNormalizedValue S a (B := permutedShape (permutedShape B τ⁻¹) τ) σ
      (permutedBlocks (B := permutedShape B τ⁻¹) τ π₀)
      (permutedParameter (B := permutedShape B τ⁻¹) τ t) 0 := by
    change IsNormalizedValue S a (B := permutedShape B (τ * τ⁻¹)) σ
      (permutedBlocks (τ * τ⁻¹) π) (permutedParameter (B := B) (τ * τ⁻¹) s) 0
    rw [mul_inv_cancel]
    exact hA
  have hD₀ : D = 0 := by
    apply Subtype.ext
    have H := hmul a N (permutedShape B τ⁻¹) π₀ hπ₀ τ σ
      (sortNeg_mul_lengthAdditive σ s hs) t (htCone (σ * τ)) C 0 D hC hzeroσ hD
    exact H.trans (LinearMap.zero_comp C.1)
  have hW₀ : W = 0 := by
    subst D
    apply Subtype.ext
    suffices h : ∀ ω : Equiv.Perm (Fin B.length), ω = ν * (σ * τ) →
        ∀ U, IsNormalizedValue S a (B := permutedShape B τ⁻¹) ω π₀ t U → U.1 = 0
      from h _ hprod.symm W hW
    rintro ω rfl U hU
    have H := hmul a N (permutedShape B τ⁻¹) π₀ hπ₀ (σ * τ) ν
      hlen t (htCone (ν * (σ * τ))) 0 E U hD hE hU
    exact H.trans (LinearMap.comp_zero (M := inducedKFinite π₀ t) E.1)
  exact hlong τ⁻¹ t ht W hW hW₀

set_option maxHeartbeats 550000 in
private theorem normalizedValue_revPerm_ne_zero_of_lengthAdditive
    (hmul : TemperedLengthAdditiveValueComposition S)
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i))
    (hhol : TemperedHolomorphyOnClosedCone S)
    (hstrict : TemperedStrictNonvanishing S)
    (hequal : TemperedInjectivityOnEqualInversions S)
    (s : Fin B.length → ℂ) (hs : Antitone (fun i => (s i).re))
    (W) (hW : IsNormalizedValue S a Fin.revPerm π s W) : W ≠ 0 := by
  let ρ := Tuple.sort (fun i => (s i).re)
  let q := ρ⁻¹
  let v := (Fin.revPerm : Equiv.Perm (Fin B.length)) * ρ
  let πq := permutedBlocks q π
  let t := permutedParameter (B := B) q s
  have hsort := (Tuple.eq_sort_iff (f := fun i => (s i).re) (σ := ρ)).mp rfl
  have hq : ∀ ij ∈ permutationInversions B.length q, 0 < (s ij.1 - s ij.2).re := by
    intro ij hij
    rw [Complex.sub_re, sub_pos]
    obtain ⟨hlt, hρ⟩ := (mem_permutationInversions_iff _ q ij).mp hij
    change ρ.symm ij.2 < ρ.symm ij.1 at hρ
    apply lt_of_le_of_ne
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hsort.1 hρ.le
    · intro heq
      have h := hsort.2 _ _ hρ
        (by simpa only [Equiv.apply_symm_apply] using heq)
      exact hlt.not_gt (by simpa only [Equiv.apply_symm_apply] using h)
  have hv : ∀ ij ∈ permutationInversions B.length v, (t ij.1 - t ij.2).re = 0 := by
    intro ij hij
    rw [Complex.sub_re, sub_eq_zero]
    obtain ⟨hlt, hρ⟩ := (mem_permutationInversions_iff _ v ij).mp hij
    change Fin.rev (ρ ij.2) < Fin.rev (ρ ij.1) at hρ
    rw [Fin.rev_lt_rev] at hρ
    exact le_antisymm (hsort.1 hlt.le) (hs hρ.le)
  have hπq : ∀ i, (πq i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (πq i) :=
    fun i => hπ (q⁻¹ i)
  obtain ⟨A, hA⟩ := (valueHolomorphic_iff (S := S) (a := a) (B := B) (π := π) q s).mp
    (hhol a N B π hπ q s (fun ij hij => (hq ij hij).le))
  obtain ⟨D, hD⟩ := (valueHolomorphic_iff (S := S) (a := a)
    (B := permutedShape B q) (π := πq) v t).mp
    (hhol a N (permutedShape B q) πq hπq v t (fun ij hij => (hv ij hij).ge))
  have hprod : v * q = Fin.revPerm := by simp [v, q, mul_assoc]
  have hlen := inversionCount_mul_of_eq_rev v q hprod
  have hsCone (ij) (hij : ij ∈ permutationInversions B.length (v * q)) :
      0 ≤ (s ij.1 - s ij.2).re := by
    rw [Complex.sub_re, sub_nonneg]
    exact hs ((mem_permutationInversions_iff _ _ _).mp hij).1.le
  suffices h : ∀ ω : Equiv.Perm (Fin B.length), ω = v * q →
      ∀ U, IsNormalizedValue S a (B := B) ω π s U → U ≠ 0 from h _ hprod.symm W hW
  rintro ω rfl U hU hzero
  have H := hmul a N B π hπ q v hlen s hsCone A D U hA hD hU
  apply hstrict a N B π hπ q s hq A hA
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change A.1 x = 0
  apply hequal a N (permutedShape B q) πq hπq v t hv D hD
  have hx := LinearMap.congr_fun H x
  rw [hzero] at hx
  change 0 = D.1 (A.1 x) at hx
  rw [map_zero]
  exact hx.symm

/-- Length-additive composition, strict nonvanishing and equal-inversion injectivity
give the tempered assertion on the closed inversion cone. -/
def TemperedBoundaryReductionFor (S : ParameterSystem F) : Prop :=
  TemperedLengthAdditiveValueComposition S →
    TemperedHolomorphyOnClosedCone S →
      TemperedStrictNonvanishing S →
        TemperedInjectivityOnEqualInversions S →
          TemperedHolomorphyFor F S

set_option maxHeartbeats 600000 in
theorem temperedHolomorphyFor_of_lengthAdditive_of_strict_and_equal
    : TemperedBoundaryReductionFor S := by
  intro hmul hhol hstrict hequal a N B π hπ σ s hs
  refine ⟨hhol a N B π hπ σ s hs, ?_⟩
  exact normalizedValue_ne_zero_of_longest_lengthAdditive (B := B) (π := π) (a := a) hmul hπ
    (fun ρ => hhol a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)))
    (fun ρ => normalizedValue_revPerm_ne_zero_of_lengthAdditive (B := permutedShape B ρ)
      (π := permutedBlocks ρ π) (a := a) hmul
      (fun i => hπ (ρ⁻¹ i)) hhol hstrict hequal) σ s hs

end Langlands.NormalizedIntertwining.Archimedean
