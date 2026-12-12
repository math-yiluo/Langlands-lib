import Batteries.Tactic.OpenPrivate
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonHalfPlanePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonHalfPlanePresentation

/-! # Gamma factors on the strict inversion cone -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

section Cone

variable {F : Type} [RCLike F] [MeasurableSpace F] {n : ℕ}

variable [BorelSpace F]

open private identityPresentation_isStrictCone from Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone

/-- Adjacent half-plane presentations compose on the strict inversion cone.
A condition on a denominator factor depending on the two inducing data is
transported to each inversion by the reduced composition. -/
theorem exists_isStrictConePresentation_of_adjacent (μ : AdditiveHaarMeasure F)
    {X : Type*} (Good : Blocks F (singletons n) → (Fin n → X) → Prop)
    (exponent : X → ℂ) (Factor : X → X → (ℂ → ℂ) → Prop)
    (hperm : ∀ π x (τ : Equiv.Perm (Fin n)), Good π x →
      Good (permutedBlocks τ π) (fun k => x (τ⁻¹ k)))
    (hadm : ∀ π x, Good π x → ∀ k, IsAdmissibleGKModule (π k).gkRep)
    (hadj : ∀ π x, Good π x → ∀ i j : Fin n, j.val = i.val + 1 →
      ∃ (P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j))) (r : ℂ → ℂ),
        IsAdjacentPresentationOnHalfPlane μ (fun k => exponent (x k)) P ∧
          (Differentiable ℂ r ∧ r ≠ 0) ∧ Factor (x i) (x j) r ∧
            ∀ s, P.den s = r (s i - s j))
    (hint : ∀ π x, Good π x → ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℂ),
      (∀ ij ∈ permutationInversions n σ,
        0 < (s ij.1 - s ij.2 + exponent (x ij.1) - exponent (x ij.2)).re) →
      ∀ (f : inducedKFinite π s) (g : Langlands.GeneralLinear n F),
        Integrable (fun x => (f : Langlands.GeneralLinear n F → ℂ)
          (inversionIntegralArgument (B := singletons n) σ x g)) (Measure.pi fun _ => μ.measure))
    (σ : Equiv.Perm (Fin n)) (π : Blocks F (singletons n)) (x : Fin n → X) (hπ : Good π x) :
    ∃ P, IsStrictConePresentation μ (fun k => exponent (x k)) σ π P ∧
      ∃ d : Fin n × Fin n → ℂ → ℂ,
        (∀ ab ∈ permutationInversions n σ,
          (Differentiable ℂ (d ab) ∧ d ab ≠ 0) ∧ Factor (x ab.1) (x ab.2) (d ab)) ∧
        ∀ s, P.den s = ∏ ab ∈ permutationInversions n σ, d ab (s ab.1 - s ab.2) := by
  suffices h : ∀ k (σ : Equiv.Perm (Fin n)), permutationInversionCount n σ = k →
      ∀ π x, Good π x → ∃ P, IsStrictConePresentation μ (fun k => exponent (x k)) σ π P ∧
        ∃ d : Fin n × Fin n → ℂ → ℂ,
          (∀ ab ∈ permutationInversions n σ,
            (Differentiable ℂ (d ab) ∧ d ab ≠ 0) ∧ Factor (x ab.1) (x ab.2) (d ab)) ∧
          ∀ s, P.den s = ∏ ab ∈ permutationInversions n σ, d ab (s ab.1 - s ab.2) from
    h _ σ rfl π x hπ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear σ π x hπ
    intro σ hk π x hπ
    let e (k : Fin n) := exponent (x k)
    by_cases hσ : σ = 1
    · subst σ
      refine ⟨identityPresentation π, identityPresentation_isStrictCone μ e π, fun _ _ => 1,
        ?_, fun s => ?_⟩
      · simp [permutationInversions_id_eq_empty]
      · change (1 : ℂ) = _
        simp [permutationInversions_id_eq_empty]
    have hd : ∃ i j : Fin n, i.val + 1 = j.val ∧ σ j < σ i := by
      cases n with
      | zero => exact (hσ (Subsingleton.elim _ _)).elim
      | succ _ => exact PositiveSpherical.exists_descent hσ
    obtain ⟨i, j, hij, hd⟩ := hd
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount n (σ * τ) + 1 = permutationInversionCount n σ :=
      permutationInversionCount_mul_simpleReflection hij hd
    have hlen : permutationInversionCount n ((σ * τ) * τ) =
        permutationInversionCount n (σ * τ) + permutationInversionCount n τ := by
      rw [hprod, show permutationInversionCount n τ = 1 from
        permutationInversionCount_simpleReflection hij]
      exact hcount.symm
    have hlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions n σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hd⟩
    obtain ⟨hinv, hdisj⟩ := permutationInversions_mul_of_length_additive (σ * τ) τ hlen
    have hsplit (s : Fin n → ℂ)
        (hs : ∀ ij ∈ permutationInversions n σ, 0 < (s ij.1 - s ij.2 + e ij.1 - e ij.2).re) :
        0 < (s i - s j + e i - e j).re ∧
          ∀ ab ∈ permutationInversions n (σ * τ),
            0 < (permutedParameter (B := singletons n) τ s ab.1 -
              permutedParameter (B := singletons n) τ s ab.2 +
                e (τ⁻¹ ab.1) - e (τ⁻¹ ab.2)).re := by
      refine ⟨hs _ hpair, fun ab hab => hs (τ⁻¹ ab.1, τ⁻¹ ab.2) ?_⟩
      rw [← hprod, hinv]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    let s₀ : Fin n → ℂ := fun k => -((k : ℕ) : ℂ) - e k
    have hs₀ : ∀ ij ∈ permutationInversions n σ,
        0 < (s₀ ij.1 - s₀ ij.2 + e ij.1 - e ij.2).re := by
      intro ij hij
      have hlt := ((mem_permutationInversions_iff _ _ _).mp hij).1
      have hlt' : ((ij.1 : ℕ) : ℝ) < ((ij.2 : ℕ) : ℝ) := by exact_mod_cast hlt
      simp only [s₀, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
      linarith
    have hπτ := hperm π x τ hπ
    obtain ⟨P, p, hP, hp, hpFactor, hPden⟩ := hadj π x hπ i j hij.symm
    obtain ⟨Q, hQ, q, hq, hQden⟩ :=
      ih _ (by omega) (σ * τ) rfl (permutedBlocks τ π) (fun k => x (τ⁻¹ k)) hπτ
    have hadmτ := hadm _ _ hπτ
    obtain ⟨h₀P, h₀Q⟩ := hsplit s₀ hs₀
    let W := P.compPermuted (τ := σ * τ) Q hadmτ (hP s₀ h₀P).1 (hQ _ h₀Q).1
    let d (ab : Fin n × Fin n) : ℂ → ℂ :=
      if ab ∈ permutationInversions n τ then p else q (permutationOnPairs τ ab)
    have hdleft (ab : Fin n × Fin n) (hab : ab ∈ permutationInversions n (σ * τ)) :
        d (permutationOnPairs τ.symm ab) = q ab := by
      have hmem : permutationOnPairs τ.symm ab ∈
          (permutationInversions n (σ * τ)).map (permutationOnPairs τ.symm).toEmbedding :=
        Finset.mem_map.mpr ⟨ab, hab, rfl⟩
      have hnot : permutationOnPairs τ.symm ab ∉ permutationInversions n τ :=
        fun h => Finset.disjoint_left.mp hdisj h hmem
      simp only [d, hnot, ↓reduceIte]
      have he : permutationOnPairs τ (permutationOnPairs τ.symm ab) = ab := by
        change (τ (τ.symm ab.1), τ (τ.symm ab.2)) = ab
        simp
      rw [he]
    rw [← hprod]
    refine ⟨W, ?_, d, ?_, ?_⟩
    · intro s hs
      rw [hprod] at hs
      obtain ⟨hsP, hsQ⟩ := hsplit s hs
      refine ⟨MeromorphicFamily.compPermuted_isRegularAt P Q hadmτ _ _ (hP s hsP).1
        (hQ _ hsQ).1, ?_⟩
      rw [MeromorphicFamily.compPermuted_value]
      refine IsIntertwiningIntegral.compPermuted hlen (hP s hsP).2 (hQ _ hsQ).2 ?_
      rw [hprod]
      exact hint π x hπ σ s hs
    · intro ab hab
      rw [hinv] at hab
      rcases Finset.mem_union.mp hab with hright | hleft
      · have hab : ab = (i, j) := by
          simpa only [show permutationInversions n τ = {(i, j)} from
            permutationInversions_adjacentSwap hij, Finset.mem_singleton] using hright
        subst ab
        simpa only [d, hright, ↓reduceIte] using And.intro hp hpFactor
      · obtain ⟨cd, hcd, rfl⟩ := Finset.mem_map.mp hleft
        change (Differentiable ℂ (d (permutationOnPairs τ.symm cd)) ∧
          d (permutationOnPairs τ.symm cd) ≠ 0) ∧
          Factor (x (τ.symm cd.1)) (x (τ.symm cd.2)) (d (permutationOnPairs τ.symm cd))
        rw [hdleft cd hcd]
        exact hq cd hcd
    · intro s
      change P.den s * Q.den (permutedParameter (B := singletons n) τ s) = _
      rw [hQden, prod_permutationInversions_mul_of_length_additive _ _ hlen]
      congr 1
      · rw [show permutationInversions n τ = {(i, j)} from permutationInversions_adjacentSwap hij,
          Finset.prod_singleton, hPden]
        have hmem : (i, j) ∈ permutationInversions n τ :=
          mem_permutationInversions_adjacentPerm hij.symm
        simp only [d, hmem, ↓reduceIte]
      · apply Finset.prod_congr rfl
        intro ab hab
        rw [hdleft ab hab]
        rfl

end Cone

section Singletons

variable {n : ℕ}

/-- The real singleton presentation has the parity Gamma denominator at each inversion. -/
theorem exists_real_singleton_strictConePresentation_with_parity
    (μ : AdditiveHaarMeasure ℝ)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsStrictConePresentation μ (fun k => (d k).exponent) σ π P ∧
      IsInversionProduct σ P.den ∧
      ∀ s, P.den s = ∏ ab ∈ permutationInversions n σ,
        RealRankOneMoments.parityRegularizer ((d ab.1).parity + (d ab.2).parity).val
          (s ab.1 - s ab.2 + (d ab.1).exponent - (d ab.2).exponent) := by
  let Good (π : Blocks ℝ (singletons n)) (d : Fin n → RealCharacterData) : Prop :=
    (∀ a, IsAdmissibleGKModule (π a).gkRep) ∧
      (∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1) ∧
      (∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
  let R (a b : RealCharacterData) (z : ℂ) :=
    RealRankOneMoments.parityRegularizer (a.parity + b.parity).val (z + a.exponent - b.exponent)
  refine (exists_isStrictConePresentation_of_adjacent μ Good RealCharacterData.exponent
    (fun a b r => r = R a b) ?_ ?_ ?_ ?_ σ π d ⟨hadm, hχ, hχmem⟩).elim ?_
  · rintro π d τ ⟨hadm, hχ, hχmem⟩
    exact ⟨fun a => hadm (τ⁻¹ a), fun a => hχ (τ⁻¹ a),
      fun a => hχmem (τ⁻¹ a)⟩
  · rintro π d ⟨hadm, -, -⟩
    exact hadm
  · rintro π d ⟨-, hχ, hχmem⟩ i j hij
    obtain ⟨P, hP, hden⟩ := exists_real_adjacentHalfPlanePresentation_of_parity hij d hχ hχmem μ
    refine ⟨P, R (d i) (d j), hP, ⟨?_, ?_⟩, rfl, congrFun hden⟩
    · exact (RealRankOneMoments.differentiable_parityRegularizer _).comp
        ((differentiable_id.add_const _).sub_const _)
    · intro he
      let z : ℂ := 1 - (d i).exponent + (d j).exponent
      have hz : z + (d i).exponent - (d j).exponent = 1 := by dsimp [z]; ring
      have hn : R (d i) (d j) z ≠ 0 := by
        dsimp only [R]
        rw [hz]
        apply RealRankOneMoments.parityRegularizer_ne_zero
        norm_num only [Complex.one_re]
        positivity
      exact hn (congrFun he z)
  · rintro π d ⟨-, hχ, -⟩ σ s hs f g
    refine integrable_of_singletonSphericalIntegral (realSingletonChar d) hχ
      (fun k => (d k).exponent.re) (norm_realSingletonChar d) ?_ f g
    refine isSingletonSphericalIntegral_real μ σ _ fun ij hij => ?_
    have h := hs ij hij
    simp only [Complex.add_re, Complex.sub_re] at h
    linarith
  · rintro P ⟨hP, q, hq, hden⟩
    exact ⟨P, hP, ⟨q, fun ab hab => (hq ab hab).1, hden⟩, fun s =>
      (hden s).trans (Finset.prod_congr rfl fun ab hab => congrFun (hq ab hab).2 _)⟩

/-- The complex singleton presentation has the full angular-weight Gamma denominator
at each inversion. -/
theorem exists_complex_singleton_strictConePresentation_with_weight
    (μ : AdditiveHaarMeasure ℂ)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsStrictConePresentation μ (fun k => (d k).exponent) σ π P ∧
      IsInversionProduct σ P.den ∧
      ∀ s, P.den s = ∏ ab ∈ permutationInversions n σ,
        ComplexRankOneMoments.chartRegularizer ((d ab.1).weight - (d ab.2).weight).natAbs
          (s ab.1 - s ab.2 + (d ab.1).exponent - (d ab.2).exponent) := by
  let Good (π : Blocks ℂ (singletons n)) (d : Fin n → ComplexCharacterData) : Prop :=
    (∀ a, IsAdmissibleGKModule (π a).gkRep) ∧
      (∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1) ∧
      (∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
  let R (a b : ComplexCharacterData) (z : ℂ) :=
    ComplexRankOneMoments.chartRegularizer (a.weight - b.weight).natAbs (z + a.exponent - b.exponent)
  refine (exists_isStrictConePresentation_of_adjacent μ Good ComplexCharacterData.exponent
    (fun a b r => r = R a b) ?_ ?_ ?_ ?_ σ π d ⟨hadm, hχ, hχmem⟩).elim ?_
  · rintro π d τ ⟨hadm, hχ, hχmem⟩
    exact ⟨fun a => hadm (τ⁻¹ a), fun a => hχ (τ⁻¹ a),
      fun a => hχmem (τ⁻¹ a)⟩
  · rintro π d ⟨hadm, -, -⟩
    exact hadm
  · rintro π d ⟨-, hχ, hχmem⟩ i j hij
    obtain ⟨P, hP, hden⟩ := exists_complex_adjacentHalfPlanePresentation_of_weight hij d hχ hχmem μ
    refine ⟨P, R (d i) (d j), hP, ⟨?_, ?_⟩, rfl, congrFun hden⟩
    · exact Complex.differentiable_one_div_Gamma.comp
        (((differentiable_id.add_const _).sub_const _).add_const _)
    · intro he
      let z : ℂ := 1 - (d i).exponent + (d j).exponent
      have hz : z + (d i).exponent - (d j).exponent = 1 := by dsimp [z]; ring
      have hn : R (d i) (d j) z ≠ 0 := by
        dsimp only [R]
        rw [hz]
        exact complex_chartRegularizer_ne_zero _ (by norm_num)
      exact hn (congrFun he z)
  · rintro π d ⟨-, hχ, -⟩ σ s hs f g
    refine integrable_of_singletonSphericalIntegral (complexSingletonChar d) hχ
      (fun k => (d k).exponent.re) (norm_complexSingletonChar d) ?_ f g
    refine isSingletonSphericalIntegral_complex μ σ _ fun ij hij => ?_
    have h := hs ij hij
    simp only [Complex.add_re, Complex.sub_re] at h
    linarith
  · rintro P ⟨hP, q, hq, hden⟩
    exact ⟨P, hP, ⟨q, fun ab hab => (hq ab hab).1, hden⟩, fun s =>
      (hden s).trans (Finset.prod_congr rfl fun ab hab => congrFun (hq ab hab).2 _)⟩

end Singletons

end Langlands.NormalizedIntertwining.Archimedean
