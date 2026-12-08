import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientRegularity
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle

/-! # Quotient regularity from length-additive composition -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex BlockShape

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F] {S : ParameterSystem F}

private theorem adjacentDescent {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    ∃ i j : Fin m, i.val + 1 = j.val ∧ σ j < σ i := by
  cases m with
  | zero => exact (hσ (Subsingleton.elim _ _)).elim
  | succ m => exact PositiveSpherical.exists_descent hσ

set_option backward.isDefEq.respectTransparency false in
omit [BorelSpace F] in
/-- The cleared cocycle transports the product presentation to the normalized
family of the composite. Its denominator retains both factor denominators. -/
private theorem exists_comp_normalizedPresentation
    {a : Fˣ}
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {N : ℕ} {B : BlockShape N} {π : Blocks F B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)} (hC : NormalizedCocycleAt S a σ τ π)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
        (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
        (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (hP : IsNormalizedPresentation S a σ π P)
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) τ (permutedBlocks σ π) Q)
    (hR : IsNormalizedPresentation S a (τ * σ) π R) :
    ∃ W, IsNormalizedPresentation S a (τ * σ) π W ∧
      ∀ t, W.den t = P.den t * Q.den (permutedParameter σ t) := by
  let θ := permutedParameter (B := B) σ
  have hθ : Differentiable ℂ θ := differentiable_pi.2 fun i => differentiable_apply (σ⁻¹ i)
  obtain ⟨s₀, hs₀⟩ := Q.den_ne_zero
  let s₁ (i : Fin B.length) := s₀ (σ i)
  have hs₁ : θ s₁ = s₀ := by
    funext i
    exact congrArg s₀ (σ.apply_symm_apply i)
  have hQopen : IsOpen {t | Q.den (θ t) ≠ 0} :=
    isOpen_ne_fun (Q.den_differentiable.continuous.comp hθ.continuous) continuous_const
  have hQnonempty : {t | Q.den (θ t) ≠ 0}.Nonempty := ⟨s₁, by
    change Q.den (θ s₁) ≠ 0
    rwa [hs₁]⟩
  obtain ⟨s, hPs, hQs⟩ :=
    (dense_ne_zero_of_differentiable P.den_differentiable P.den_ne_zero).exists_mem_open
      hQopen hQnonempty
  let W := P.compPermuted Q (fun i => (hπ (σ⁻¹ i)).2) hPs hQs
  refine ⟨W, isNormalizedPresentation_of_cleared_eq hε hR ?_, fun _ => rfl⟩
  intro t
  exact Subtype.ext (hC P Q R hP hQ hR t)

set_option maxHeartbeats 1000000 in
/-- An adjacent root denominator for discrete series gives denominators indexed by
the inversions of an arbitrary permutation. A length-additive decomposition into
adjacent swaps supplies the factors and the cleared cocycle identifies the product. -/
theorem exists_discreteSeries_normalizedPresentation_inversionFactors_of_lengthAdditive
    (hAdj : DiscreteSeriesAdjacentRootPresentationFor F S)
    (hC : LengthAdditiveDiscreteSeriesCocycleFor F S)
    (hExist : DiscreteSeriesNormalizedPresentationExistenceFor F S)
    (a : Fˣ) (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
        (d : Fin B.length × Fin B.length → ℂ → ℂ),
      IsNormalizedPresentation S a σ π P ∧
      (∀ ij ∈ permutationInversions B.length σ, Differentiable ℂ (d ij) ∧ d ij ≠ 0) ∧
      ∀ t, P.den t = ∏ ij ∈ permutationInversions B.length σ, d ij (t ij.1 - t ij.2) := by
  classical
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases hσ : σ = 1
    · subst σ
      choose x d hparam hdisc hd using fun i => (hπ i).2
      refine ⟨identityPresentation π, fun _ _ => 1,
        identityPresentation_isNormalized S a π hparam, ?_, ?_⟩ <;>
        simp [permutationInversions_id_eq_empty, identityPresentation]
    obtain ⟨i, j, hij, hd⟩ := adjacentDescent hσ
    let v := Equiv.swap i j
    let u := σ * v
    have huv : u * v = σ := by simp [u, v, mul_assoc]
    have hdec : permutationInversionCount B.length u + 1 = permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij hd
    have hlen : permutationInversionCount B.length (u * v) =
        permutationInversionCount B.length u + permutationInversionCount B.length v := by
      rw [huv, show permutationInversionCount B.length v = 1 from
        permutationInversionCount_simpleReflection hij, hdec]
    have hlt : permutationInversionCount B.length u < k := by omega
    obtain ⟨P, f, hP, hf, hPden⟩ := hAdj a N B π hπ i j hij
    have hfne : f ≠ 0 := by
      obtain ⟨s, hs⟩ := P.den_ne_zero
      exact fun he => hs (by simp [hPden, he])
    obtain ⟨Q, g, hQ, hg, hQden⟩ := ih _ hlt (B := permutedShape B v)
      (π := permutedBlocks v π) (fun l => hπ (v⁻¹ l)) u rfl
    obtain ⟨R, hR⟩ := hExist a N B π hπ (u * v)
    obtain ⟨W, hW, hWden⟩ := exists_comp_normalizedPresentation
      hε (fun i => (hπ i).1) (hC a N B π hπ v u hlen) hP hQ hR
    let d (p : Fin B.length × Fin B.length) :=
      if p = (i, j) then f else g (permutationOnPairs v p)
    rw [← huv]
    have hinv := permutationInversions_mul_of_length_additive u v hlen
    have hv : permutationInversions B.length v = {(i, j)} := permutationInversions_adjacentSwap hij
    have hmap (p) (hp : p ∈ permutationInversions B.length u) :
        permutationOnPairs v.symm p ≠ (i, j) := by
      intro he
      exact Finset.disjoint_left.mp hinv.2
        (by rw [hv, ← he]; exact Finset.mem_singleton_self _)
        (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    have hdmap (p) (hp : p ∈ permutationInversions B.length u) :
        d (permutationOnPairs v.symm p) = g p := by
      change (if permutationOnPairs v.symm p = (i, j) then f
        else g (permutationOnPairs v (permutationOnPairs v.symm p))) = g p
      rw [ite_eq_right (hmap p hp)]
      exact congrArg g ((permutationOnPairs v).apply_symm_apply p)
    refine ⟨W, d, hW, ?_, ?_⟩
    · rw [hinv.1, hv]
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain rfl := Finset.mem_singleton.mp hp
        simpa [d] using ⟨hf, hfne⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        change Differentiable ℂ (d (permutationOnPairs v.symm q)) ∧ d (permutationOnPairs v.symm q) ≠ 0
        rw [hdmap q hq]
        exact hg q hq
    · intro t
      rw [hWden, hPden, hQden, prod_permutationInversions_mul_of_length_additive u v hlen,
        hv, Finset.prod_singleton]
      have hfirst : d (i, j) = f := by simp [d]
      rw [hfirst]
      congr 1
      exact Finset.prod_congr rfl fun p hp => by
        rw [hdmap p hp]
        rfl

omit [BorelSpace F] in
/-- Inversion denominators pull back to a genuine presentation when all the
inverted parameter differences remain surjective. -/
private theorem exists_restricted_inversionFactors {a : Fˣ} {N : ℕ} {B : BlockShape N}
    {π : Blocks F B} {σ : Equiv.Perm (Fin B.length)}
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P)
    {d : Fin B.length × Fin B.length → ℂ → ℂ}
    (hd : ∀ p ∈ permutationInversions B.length σ, Differentiable ℂ (d p) ∧ d p ≠ 0)
    (hPden : ∀ t, P.den t = ∏ p ∈ permutationInversions B.length σ, d p (t p.1 - t p.2))
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ} (hθ : Differentiable ℂ θ)
    (hsurj : ∀ p ∈ permutationInversions B.length σ,
      Function.Surjective fun t => θ t p.1 - θ t p.2) :
    ∃ U, IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ U ∧
      ∀ t, U.den t = ∏ p ∈ permutationInversions B.length σ, d p (θ t p.1 - θ t p.2) := by
  let I := {p // p ∈ permutationInversions B.length σ}
  let f (p : I) (t : κ → ℂ) := d p.1 (θ t p.1.1 - θ t p.1.2)
  have hfd (p : I) : Differentiable ℂ (f p) :=
    (hd p.1 p.2).1.comp ((differentiable_pi.1 hθ p.1.1).sub (differentiable_pi.1 hθ p.1.2))
  have hfne (p : I) : ∃ t, f p t ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.mp (hd p.1 p.2).2
    change d p.1 z ≠ 0 at hz
    obtain ⟨t, ht⟩ := hsurj p.1 p.2 z
    exact ⟨t, by simpa only [f, ht] using hz⟩
  have hDense : Dense (⋂ p : I, {t | f p t ≠ 0}) :=
    dense_iInter_of_isOpen
      (fun p => isOpen_ne_fun (hfd p).continuous continuous_const)
      (fun p => dense_ne_zero_of_differentiable (hfd p) (hfne p))
  obtain ⟨s, hs⟩ := hDense.nonempty
  have hPs : P.den (θ s) ≠ 0 := by
    rw [hPden]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => Set.mem_iInter.mp hs ⟨p, hp⟩
  let U := P.pullback θ hθ ⟨s, hPs⟩
  exact ⟨U, ⟨P, hP, hθ.continuous,
    dense_ne_zero_of_differentiable (P.den_differentiable.comp hθ) ⟨s, hPs⟩, fun _ => rfl⟩,
    fun t => hPden (θ t)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- In the discrete-series segment diagram, an order-preserving permutation
within each segment has inversions only between distinct segments. The
presentation after reversal therefore restricts to the segment parameter
space with a product of entire functions along affine forms as denominator. -/
theorem exists_discreteSeries_crossSegmentPresentation_inversionFactors_of_lengthAdditive
    (hAdj : DiscreteSeriesAdjacentRootPresentationFor F S)
    (hC : LengthAdditiveDiscreteSeriesCocycleFor F S)
    (hExist : DiscreteSeriesNormalizedPresentationExistenceFor F S)
    (a : Fˣ) (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {m : ℕ} (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (x : Fin m → ℝ) (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hσ : ∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (segmentPosition k ⟨i, c⟩) < σ (segmentPosition k ⟨i, d⟩)) :
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let w := segmentReversal k
    let B := permutedShape S₀ w'⁻¹
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₃ := permutedShape B (w * w')
    let ρ₃ := permutedBlocks (B := B) (w * w') π'
    let lam₃ := fun t => permutedParameter (B := B) (w * w') (lam' t)
    ∃ (U : MeromorphicFamily (B := S₃) ρ₃ (permutedBlocks (B := S₃) σ ρ₃) lam₃
        (fun t => permutedParameter (B := S₃) σ (lam₃ t)))
      (d : Fin S₃.length × Fin S₃.length → ℂ → ℂ)
      (ℓ : Fin S₃.length × Fin S₃.length → (Fin m → ℂ) →L[ℂ] ℂ)
      (b : Fin S₃.length × Fin S₃.length → ℂ),
      IsRestrictedPresentation (IsNormalizedPresentation S a (B := S₃) σ ρ₃) lam₃ U ∧
      (∀ p ∈ permutationInversions S₃.length σ, Differentiable ℂ (d p)) ∧
      ∀ t, U.den t = ∏ p ∈ permutationInversions S₃.length σ, d p (ℓ p t + b p) := by
  classical
  intro μ S₀ w B π' lam' S₃ ρ₃ lam₃
  let idx (p : Fin S₃.length) := ((segmentPosition k).symm p).1
  have hidx (p : Fin S₃.length) : idx (w.symm p) = idx p := by
    obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective p
    change ((segmentPosition k).symm ((segmentReversal k).symm
      (segmentPosition k ⟨i, c⟩))).1 = _
    rw [segmentReversal_symm, segmentReversal_position]
    simp [idx]
  have hperm (t : Fin m → ℂ) (p : Fin S₃.length) :
      lam₃ t p = segmentParameter k (μ t) (w.symm p) := by
    change segmentParameter k (μ t) (w' (w'.symm (w.symm p))) = _
    rw [Equiv.apply_symm_apply]
  have hparam (t : Fin m → ℂ) (p : Fin S₃.length) :
      lam₃ t p = t (idx p) + lam₃ 0 p := by
    rw [hperm, hperm]
    simp only [segmentParameter, μ, Pi.zero_apply, zero_add]
    change _ + (t (idx (w.symm p)) + _) = t (idx p) + (_ + _)
    rw [hidx]
    ring
  have hne (p : Fin S₃.length × Fin S₃.length) (hp : p ∈ permutationInversions S₃.length σ) :
      idx p.1 ≠ idx p.2 := by
    rcases p with ⟨p, q⟩
    obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective p
    obtain ⟨⟨j, d⟩, rfl⟩ := (segmentPosition k).surjective q
    intro h
    have hij : i = j := by simpa [idx] using h
    subst j
    obtain ⟨hpq, hinv⟩ := (mem_permutationInversions_iff _ _ _).mp hp
    rcases (BlockShape.finSigmaFinEquiv_lt_iff (L := fun i => k i + 1) ⟨i, c⟩ ⟨i, d⟩).mp hpq with
      hi | ⟨_, hcd⟩
    · exact (lt_irrefl i hi).elim
    · exact lt_asymm (hσ i c d hcd) hinv
  let ℓ (p : Fin S₃.length × Fin S₃.length) : (Fin m → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (idx p.1) -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (idx p.2)
  let b (p : Fin S₃.length × Fin S₃.length) := lam₃ 0 p.1 - lam₃ 0 p.2
  have hform (t : Fin m → ℂ) (p : Fin S₃.length × Fin S₃.length) :
      lam₃ t p.1 - lam₃ t p.2 = ℓ p t + b p := by
    rw [hparam t p.1, hparam t p.2]
    change _ = t (idx p.1) - t (idx p.2) + (lam₃ 0 p.1 - lam₃ 0 p.2)
    ring
  have hsurj (p) (hp : p ∈ permutationInversions S₃.length σ) :
      Function.Surjective fun t => lam₃ t p.1 - lam₃ t p.2 := by
    intro z
    let t (i : Fin m) := if i = idx p.1 then z - b p else 0
    refine ⟨t, ?_⟩
    change lam₃ t p.1 - lam₃ t p.2 = z
    rw [hform]
    change t (idx p.1) - t (idx p.2) + b p = z
    simp only [t, ite_eq_left rfl, ite_eq_right (hne p hp).symm, sub_zero, sub_add_cancel]
  have hdiff : Differentiable ℂ lam₃ :=
    differentiable_pi.2 fun p => by
      rw [show (fun t => lam₃ t p) = (fun t => t (idx p) + lam₃ 0 p) from
        funext fun t => hparam t p]
      exact (differentiable_apply (idx p)).add_const _
  have hπ₃ (p : Fin S₃.length) :
      (ρ₃ p).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (ρ₃ p) y :=
    hπ ((segmentPosition k).symm (w' ((w * w')⁻¹ p))).1
  obtain ⟨P, d, hP, hd, hPden⟩ :=
    exists_discreteSeries_normalizedPresentation_inversionFactors_of_lengthAdditive hAdj hC hExist a hε hπ₃ σ
  obtain ⟨U, hU, hUden⟩ := exists_restricted_inversionFactors hP hd hPden hdiff hsurj
  refine ⟨U, d, ℓ, b, hU, fun p hp => (hd p hp).1, fun t => (hUden t).trans ?_⟩
  exact Finset.prod_congr rfl fun p _ => congrArg (d p) (hform t p)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The cross-segment inversion denominator and local image equality give a
regular presentation on the embedded induction of the segment quotients. -/
theorem discreteSeriesQuotientRegularityViaImages_of_lengthAdditive
    (hAdj : DiscreteSeriesAdjacentRootPresentationFor F S)
    (hC : LengthAdditiveDiscreteSeriesCocycleFor F S)
    (hExist : DiscreteSeriesNormalizedPresentationExistenceFor F S)
    (hε : ∀ (c : Fˣ) xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys c z : ℂ))) :
    DiscreteSeriesQuotientRegularityViaImagesFor F S := by
  intro c m n k π hπ x J _ σ w' s μ S₀ SJ w B π' lam' S₃ ρ₃ lam₃ ρ₅ lam₅ H₆
    hσ P₃ P₅ _ h₅s E e he hinj hrange _ hcomp
  obtain ⟨P₆, d, ℓ, b, h₆, hd, hden⟩ :=
    exists_discreteSeries_crossSegmentPresentation_inversionFactors_of_lengthAdditive
      hAdj hC hExist c (hε c) n k π hπ x σ w' hσ
  have hnonzero : ∃ t, ∏ p ∈ permutationInversions S₃.length σ, d p (ℓ p t + b p) ≠ 0 := by
    obtain ⟨t, ht⟩ := P₆.den_ne_zero
    exact ⟨t, hden t ▸ ht⟩
  obtain ⟨L, q, hL, hqd, hqs, hfactor⟩ :=
    exists_hyperplaneProduct_factor_of_finset_prod _ ℓ b d hd hnonzero s
  have hθ₅ : Continuous lam₅ := by
    refine continuous_pi fun j => ?_
    simp only [lam₅, lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have hadm₃ (j : Fin S₃.length) : IsAdmissibleGKModule (ρ₃ j).gkRep :=
    (hπ ((segmentPosition k).symm (w' ((w * w')⁻¹ j))).1).1.2
  have hadm₅ (j : Fin (permutedShape B (σ * (w * w'))).length) :
      IsAdmissibleGKModule (ρ₅ j).gkRep :=
    (hπ ((segmentPosition k).symm (w' ((σ * (w * w'))⁻¹ j))).1).1.2
  have hnum t f := LinearMap.congr_fun (hcomp P₆ h₆ t) f
  obtain ⟨Q, hQs, hQ⟩ := exists_regularPrecompFixedChart_of_locally_equal_range
    P₃ P₅ P₆ E e he hinj hrange hnum h₅s L hL q hqd hqs
    (fun t => (hden t).trans (hfactor t)) continuous_id hθ₅ hadm₃ hadm₅
  exact ⟨Q, ⟨P₆, h₆, hQ⟩, hQs⟩

/-- Local equality of images and the cleared composition identity imply
regularity on the segment quotient over either archimedean field. -/
def DiscreteSeriesQuotientRegularityViaImagesStatement : Prop :=
  DiscreteSeriesQuotientRegularityViaImagesFor ℝ realParameterSystem ∧
    DiscreteSeriesQuotientRegularityViaImagesFor ℂ complexParameterSystem

theorem discreteSeriesQuotientRegularityViaImages : DiscreteSeriesQuotientRegularityViaImagesStatement :=
  ⟨discreteSeriesQuotientRegularityViaImages_of_lengthAdditive
      discreteSeriesAdjacentRootPresentation_real lengthAdditiveDiscreteSeriesCocycle.1
      discreteSeriesNormalizedPresentationExistence_real realPairEpsilon_differentiable,
    discreteSeriesQuotientRegularityViaImages_of_lengthAdditive
      discreteSeriesAdjacentRootPresentation_complex lengthAdditiveDiscreteSeriesCocycle.2
      discreteSeriesNormalizedPresentationExistence_complex complexPairEpsilon_differentiable⟩

end Langlands.NormalizedIntertwining.Archimedean
