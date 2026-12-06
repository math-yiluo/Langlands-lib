import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# The identity permutation in archimedean intertwining

The empty block-inversion integral is evaluation at the original argument. The empty
normalizing products give a normalized family whose value is the identity everywhere.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem weylRepresentative_one : weylRepresentative F B 1 = 1 := by
  have hblock : B.blockPermutation 1 = 1 := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨j, x⟩, rfl⟩ := B.indexEquiv.surjective i
    exact B.blockPermutation_index 1 j x
  have hsign (i : Fin N) : titsExponent (1 : Equiv.Perm (Fin N)) i = 0 := by
    unfold titsExponent
    have h : (Finset.univ.filter fun k =>
        i < k ∧ (1 : Equiv.Perm (Fin N)) k < (1 : Equiv.Perm (Fin N)) i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro k hk
      have hk := (Finset.mem_filter.1 hk).2
      exact lt_asymm hk.1 hk.2
    rw [h, Finset.card_empty]
  have hdiag : titsSign F (1 : Equiv.Perm (Fin N)) = 1 := by
    apply Units.ext
    simp [titsSign, hsign]
  simp [weylRepresentative, hblock, titsLift, hdiag]

private theorem inversionRadical_one (x : InversionCoordinates B 1 → F) :
    inversionRadical F B 1 x = 1 := by
  have hzero : (fun (ij : B.UpperPair) (a : Fin (B.size ij.1.1)) (b : Fin (B.size ij.1.2)) =>
      if h : (1 : Equiv.Perm (Fin B.length))⁻¹ ij.1.2 <
          (1 : Equiv.Perm (Fin B.length))⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0) =
      fun _ _ _ => 0 := by
    funext ij a b
    exact dite_eq_right (not_lt_of_ge ij.2.le)
  have hr : inversionRadical F B 1 x = B.radicalMatrix F (fun _ _ _ => 0) :=
    congrArg (B.radicalMatrix F) hzero
  rw [hr]
  apply Units.ext
  change Matrix.reindex B.indexEquiv B.indexEquiv (B.sigmaRadicalMatrix F (fun _ _ _ => 0)) = 1
  have hmatrix : B.sigmaRadicalMatrix F (fun _ _ _ => 0) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [BlockShape.sigmaRadicalMatrix, Matrix.one_apply, hij]
  rw [hmatrix]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- The constant meromorphic presentation of the identity on the induced module. -/
def identityPresentation (π : Blocks F B) :
    MeromorphicFamily π (permutedBlocks 1 π) id (permutedParameter 1) where
  den _ := 1
  den_differentiable := differentiable_const (1 : ℂ)
  den_ne_zero := ⟨0, one_ne_zero⟩
  chartNumerator _ := LinearMap.id
  chartNumerator_differentiable φ k m := differentiable_const (φ k m)
  num s := HarishChandraPair.coefficientIntertwinersId (inducedRep π s) (inducedLie π s)
  chart _ _ := rfl

private theorem identityPresentation_value (π : Blocks F B) (s : Fin B.length → ℂ) :
    (identityPresentation π).value s =
      HarishChandraPair.coefficientIntertwinersId (inducedRep π s) (inducedLie π s) := by
  change ((1 : ℂ)⁻¹ • _) = _
  rw [inv_one, one_smul]
  rfl

private theorem identityIntegral [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    (f : Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F) :
    Integrable (fun x : InversionCoordinates B 1 → F =>
      f ((weylRepresentative F B 1)⁻¹ * inversionRadical F B 1 x * g))
      (Measure.pi fun _ => μ.measure) ∧
    ∫ x, f ((weylRepresentative F B 1)⁻¹ * inversionRadical F B 1 x * g)
        ∂(Measure.pi fun _ => μ.measure) = f g := by
  let : IsEmpty (InversionCoordinates B (1 : Equiv.Perm (Fin B.length))) :=
    ⟨fun x => lt_asymm x.1.1.2 x.1.2⟩
  simp only [weylRepresentative_one, inversionRadical_one, inv_one, one_mul]
  rw [Measure.pi_of_empty (x := fun _ => 0)]
  exact ⟨integrable_const _, by simp [integral_const, Measure.real]⟩

/-- The constant identity presentation presents the unnormalized integral for any Haar
measure on the field. -/
theorem identityPresentation_isUnnormalized [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    (π : Blocks F B) : IsUnnormalizedPresentation μ 1 π (identityPresentation π) := by
  refine ⟨0, fun s _ => ⟨one_ne_zero, ?_⟩⟩
  rw [identityPresentation_value]
  intro f g
  exact identityIntegral μ f g

variable [MeasurableSpace F] (S : ParameterSystem F)

/-- For blocks with parameters the identity is also a normalized presentation. -/
theorem identityPresentation_isNormalized (a : Fˣ) (π : Blocks F B)
    {ds : Fin B.length → List S.Param} (hds : IsBlockParameters S π ds) :
    IsNormalizedPresentation S a 1 π (identityPresentation π) := by
  refine ⟨ds, identityPresentation π, hds, identityPresentation_isUnnormalized _ π, ?_⟩
  intro s
  simp [normalizingNumerator, normalizingDenominator, permutationInversions_id_eq_empty]

/-- The normalized family of the identity permutation is holomorphic everywhere if the
blocks have parameters. -/
theorem normalizedHolomorphicAt_one (a : Fˣ) (π : Blocks F B) (s : Fin B.length → ℂ)
    {ds : Fin B.length → List S.Param} (hds : IsBlockParameters S π ds) :
    IsNormalizedHolomorphicAt S a 1 π s :=
  ⟨identityPresentation π, identityPresentation_isNormalized S a π hds, one_ne_zero⟩

/-- Every value of the normalized family for the identity permutation is the identity
of the induced module. -/
theorem normalizedValue_one (a : Fˣ) {π : Blocks F B} {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks 1 π) (permutedParameter 1 s)}
    (hA : IsNormalizedValue S a 1 π s A) :
    A = HarishChandraPair.coefficientIntertwinersId (inducedRep π s) (inducedLie π s) := by
  obtain ⟨P, ⟨ds, P₀, _, ⟨c, h₀⟩, hP⟩, hreg, rfl⟩ := hA
  have ⟨hreg₀, hint⟩ := h₀ s (by simp [permutationInversions_id_eq_empty])
  have hval : P₀.value s =
      HarishChandraPair.coefficientIntertwinersId (inducedRep π s) (inducedLie π s) := by
    apply Subtype.ext
    ext f g
    exact (hint f g).2.symm.trans (identityIntegral (S.selfDualMeasure a) f g).2
  have heq : P₀.den s • P.num s = P.den s • P₀.num s := by
    simpa [normalizingNumerator, normalizingDenominator, permutationInversions_id_eq_empty] using hP s
  rw [← hval]
  change (P.den s)⁻¹ • P.num s = (P₀.den s)⁻¹ • P₀.num s
  have hmul := congrArg (fun A => ((P.den s)⁻¹ * (P₀.den s)⁻¹) • A) heq
  rw [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hreg₀, mul_one, mul_right_comm,
    inv_mul_cancel₀ hreg, one_mul] at hmul
  exact hmul

end Langlands.NormalizedIntertwining.Archimedean
