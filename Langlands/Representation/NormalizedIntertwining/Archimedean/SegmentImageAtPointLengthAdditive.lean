import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexCharacterCocycle
import Langlands.Group.GL.PermutationInversionCancellation
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy

/-! # Length additivity for the coarse segment reversal -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.FunctionalEquationComparison.CompletedEquationAdapter

open private regularLocus_permuted openDense_den openDense_inter
  from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle

/-- In MW §I.11, condition (a) with `ε ≤ 1` keeps the copies of each segment in
order. Multiplication by the reversal therefore cancels no inversions. -/
theorem segmentReversal_mul_length_of_parameter_gap {m : ℕ} (k : Fin m → ℕ)
    (s : Fin m → ℂ) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) {ε : ℝ} (hε : ε ≤ 1)
    (hgap : ∀ i j, i < j → -ε < (segmentParameter k s (w' i) - segmentParameter k s (w' j)).re) :
    permutationInversionCount _ (segmentReversal k * w') =
      permutationInversionCount _ (segmentReversal k) + permutationInversionCount _ w' := by
  have hno (i j : Fin (∑ i, (k i + 1))) (hij : i < j) (hji : w' j < w' i)
      (hw : segmentReversal k (w' i) < segmentReversal k (w' j)) : False := by
    have hmem : (w' j, w' i) ∈ permutationInversions _ (segmentReversal k) :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hji, hw⟩
    obtain ⟨⟨a, c⟩, hc⟩ := (segmentPosition k).surjective (w' j)
    obtain ⟨⟨b, d⟩, hd⟩ := (segmentPosition k).surjective (w' i)
    rw [← hc, ← hd] at hmem
    obtain ⟨rfl, hcd⟩ := (mem_segmentReversal_inversions_positions k a b c d).mp hmem
    have hcd' : (c.val : ℝ) + 1 ≤ (d.val : ℝ) := by exact_mod_cast hcd
    have hparam (e : Fin (k a + 1)) :
        segmentParameter k s (segmentPosition k ⟨a, e⟩) =
          (((k a : ℝ) / 2 - (e : ℕ) : ℝ) : ℂ) + s a :=
      congrArg (fun z : Σ i, Fin (k i + 1) =>
        (((k z.1 : ℝ) / 2 - (z.2 : ℕ) : ℝ) : ℂ) + s z.1)
        ((segmentPosition k).symm_apply_apply ⟨a, e⟩)
    have h := hgap i j hij
    rw [← hc, ← hd, hparam c, hparam d] at h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h
    linarith
  have hprod := prod_permutationInversions_mul_of_cancelled_pairs (segmentReversal k) w'
    (fun _ => Multiplicative.ofAdd (1 : ℕ)) (fun i j hij hji hw => (hno i j hij hji hw).elim)
  have hpow (l : ℕ) : (Multiplicative.ofAdd (1 : ℕ) ^ l).toAdd = l := by simp
  have hmul (a b : Multiplicative ℕ) : (a * b).toAdd = a.toAdd + b.toAdd := rfl
  simpa only [Finset.prod_const, hmul, hpow,
    permutationInversionCount_eq_card_permutationInversions, Nat.add_comm] using
    congrArg Multiplicative.toAdd hprod

section Composition

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {S : ParameterSystem F} {N : ℕ} {B : BlockShape N} {π : Blocks F B} {a : Fˣ}
  {σ τ : Equiv.Perm (Fin B.length)}

set_option backward.isDefEq.respectTransparency false in
/-- On length-additive products the composition of normalized presentations is
itself a normalized presentation. Uniqueness gives the cleared cocycle. -/
private theorem normalizedCocycleAt_of_lengthAdditive_of_parameters
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hpar : ∀ i {xs ys : List S.Param}, S.IsParameter (π i) xs →
      S.IsParameter (π i) ys → xs.Perm ys)
    (hL : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' →
      S.pairEpsilon xs ys = S.pairEpsilon xs' ys')
    (hR : ∀ xs ys : List S.Param, ∃ R : ℝ, ∀ z : ℂ, R < z.re →
      (S.pairL xs ys).denominator z ≠ 0)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    NormalizedCocycleAt S a σ τ π := by
  intro P Q R hP hQ hR'
  have hW : ∃ W, IsUnnormalizedPresentation (S.selfDualMeasure a) (τ * σ) π W := by
    obtain ⟨_, W, _, hW, _⟩ := hR'
    exact ⟨W, hW⟩
  obtain ⟨s, hPs, hQs⟩ := (openDense_inter (openDense_den P)
    (regularLocus_permuted Q.den_differentiable Q.den_ne_zero σ)).2.nonempty
  have hcomp := isNormalizedPresentation_compPermuted_of_lengthAdditive
    hlen hπ hpar hL (fun hx hy z => congrFun (congrFun (hE hx hy) a) z)
    hW hP hQ hPs hQs
  intro t
  exact congrArg Subtype.val (normalizedPresentation_cross_eq S
    (fun _ _ _ _ => hL) (fun _ _ _ _ => hE) hR (fun i _ _ => hpar i) hR' hcomp t)

end Composition

/-- The length-additive part of the normalized cocycle on irreducible admissible blocks. -/
def LengthAdditiveNormalizedCocycleFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) → ∀ (σ τ : Equiv.Perm (Fin B.length)),
    permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ →
    NormalizedCocycleAt S a σ τ π

end Langlands.NormalizedIntertwining.Archimedean
