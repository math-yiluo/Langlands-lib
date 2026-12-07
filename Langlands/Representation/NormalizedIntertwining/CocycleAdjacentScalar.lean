import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentWeyl
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.Classification.SegmentFullJacquetCentral

/-! # Evaluation at block scalars of order dividing two -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N)

private theorem positiveCharacter_apply_of_sq_eq_one {G : Type*} [Monoid G]
    (χ : G →* ℝ≥0ˣ) {g : G} (hg : g ^ 2 = 1) : χ g = 1 := by
  have hχ : χ g ^ 2 = 1 := by rw [← map_pow, hg, map_one]
  apply Units.ext
  exact (pow_eq_one_iff_of_nonneg (show 0 ≤ (χ g : ℝ≥0) from zero_le) two_ne_zero).1 (by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝ≥0ˣ => (r : ℝ≥0)) hχ)

private theorem determinantComplexPower_apply_of_sq_eq_one {n : ℕ}
    (s : ℂ) {g : GeneralLinear n F.Carrier} (hg : g ^ 2 = 1) :
    T.determinantComplexPower n s g = 1 := by
  have h := positiveCharacter_apply_of_sq_eq_one (T.determinantNorm n) hg
  apply Units.ext
  simp [T.determinantComplexPower_apply, h]

private theorem inducedEval_parabolic_mul_expanded (π : Blocks.{uF, uV} T B)
    {s : Fin B.length → ℂ} (f : induced T B π s) (q : B.parabolic F.Carrier)
    (x : GeneralLinear N F.Carrier) :
    inducedEval f ((q : GeneralLinear N F.Carrier) * x) =
      ((T.parabolicHalfModulus B q : ℂ) *
          ((∏ i, T.determinantComplexPower (B.size i) (s i)
            (B.leviProjection F.Carrier q i) : ℂˣ) : ℂ)) •
        blockTensorRepresentation T B π (B.leviProjection F.Carrier q) (inducedEval f x) := by
  let := T.topology
  have h := f.1.property q x
  have htwist := blockTensor_twistedBlocks (T := T) (B := B) (π := π) s
    (B.leviProjection F.Carrier q)
  rw [← Units.coe_prod] at htwist
  rw [mul_smul, ← LinearMap.smul_apply, ← htwist]
  exact h

/-- Left multiplication by a block scalar of order dividing two acts on induced
functions through the product of the original scalar characters. -/
theorem inducedEval_blockScalar_mul (π : Blocks.{uF, uV} T B)
    {ω : Fin B.length → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := T.topology
      ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    (s : Fin B.length → ℂ) (z : Fin B.length → F.Carrierˣ) (hz : ∀ i, z i ^ 2 = 1)
    (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval f (B.blockScalar F.Carrier z * g) =
      (∏ i, (ω i (z i) : ℂ)) • inducedEval f g := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let m := B.blockScalarLevi F.Carrier z
  let q := B.leviInParabolic F.Carrier m
  have hm : m ^ 2 = 1 := by rw [← map_pow, (funext hz : z ^ 2 = 1), map_one]
  have hq : T.parabolicHalfModulus B q = 1 := by
    rw [T.parabolicHalfModulus_section, T.leviHalfModulus_eq_one]
    exact positiveCharacter_apply_of_sq_eq_one (T.leviModulus B) hm
  have htwist (i : Fin B.length) :
      T.determinantComplexPower (B.size i) (s i) (m i) = 1 := by
    change T.determinantComplexPower (B.size i) (s i) (GeneralLinear.scalar (z i)) = 1
    exact determinantComplexPower_apply_of_sq_eq_one T (s i) (by rw [← map_pow, hz, map_one])
  change inducedEval f ((q : GeneralLinear N F.Carrier) * g) = _
  rw [inducedEval_parabolic_mul_expanded T B π, hq, B.leviProjection_section]
  simp only [htwist, Finset.prod_const_one, Units.val_one, one_mul, one_smul]
  exact SegmentFullJacquet.blockTensor_blockScalarLevi hω z _

/-- Replacing the signed adjacent lift by the permutation matrix in the integrand
extracts the scalar character of the sign on the source block. -/
theorem inducedEval_adjacentLift_inv_mul {i j : Fin B.length}
    (hij : i.val + 1 = j.val) (π : Blocks.{uF, uV} T B)
    {ω : Fin B.length → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := T.topology
      ∀ k, Classification.HasScalarCharacter (π k).representation GeneralLinear.scalar (ω k))
    (s : Fin B.length → ℂ) (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval f ((weylRepresentative B (Equiv.swap i j))⁻¹ * g) =
      (∏ k, (ω k (adjacentLiftSigns (F := F) B i j k) : ℂ)) •
        inducedEval f ((permutation N F.Carrier (coordinatePerm B (Equiv.swap i j)))⁻¹ * g) := by
  let z := adjacentLiftSigns (F := F) B i j
  have hz (k : Fin B.length) : z k ^ 2 = 1 := by
    simp only [z, adjacentLiftSigns, pow_right_comm _ _ 2, neg_one_sq, one_pow]
  have hd : (B.blockScalar F.Carrier z)⁻¹ = B.blockScalar F.Carrier z := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_two, ← map_pow, (funext hz : z ^ 2 = 1), map_one]
  rw [weylRepresentative_adjacent B hij, mul_inv_rev, hd, mul_assoc]
  exact inducedEval_blockScalar_mul T B π hω s z hz f _

/-- In the unsigned coordinates of an adjacent intertwiner, the convergent
weak integral gives the signed value divided by the product of scalar
characters of the sign matrix. -/
theorem adjacentIntegral_unsignedCoordinates {i j : Fin B.length}
    (hij : i.val + 1 = j.val) (π : Blocks.{uF, uV} T B)
    {ω : Fin B.length → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := T.topology
      ∀ k, Classification.HasScalarCharacter (π k).representation GeneralLinear.scalar (ω k))
    (μ : @Measure F.Carrier (@borel F.Carrier T.topology)) (s : Fin B.length → ℂ) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    let t := Equiv.swap i j
    ∀ {A : InducedMap T B π s (permutedBlocks t π) (permutedParameter t s)},
      IsIntertwiningIntegral μ t π s A →
      ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier),
        SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation
          (Measure.pi fun _ : InversionCoordinates B t => μ)
          (fun x => inducedEval (π := π) (s := s) f
            ((permutation N F.Carrier (coordinatePerm B t))⁻¹ * inversionRadical B t x * g))
          ((∏ k, (ω k (adjacentLiftSigns (F := F) B i j k) : ℂ))⁻¹ •
            ((tensorReindex π t).symm (inducedEval (π := permutedBlocks t π)
              (s := permutedParameter t s) (A f) g))) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro t A h f g
  let c : ℂ := ∏ k, (ω k (adjacentLiftSigns (F := F) B i j k) : ℂ)
  let ev : (InversionCoordinates B t → F.Carrier) → BlockTensor T B π :=
    fun x => inducedEval (π := π) (s := s) f
      ((permutation N F.Carrier (coordinatePerm B t))⁻¹ * inversionRadical B t x * g)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => Units.ne_zero _)
  have harg : (fun x => inducedEval (π := π) (s := s) f (inversionArgument B t x g)) =
      c • ev := by
    funext x
    rw [inversionArgument, mul_assoc, Pi.smul_apply,
      inducedEval_adjacentLift_inv_mul T B hij π hω s f, ← mul_assoc]
  have hi := intertwiningIntegral_coordinates μ t π s h f g
  rw [harg] at hi
  have hcancel : c⁻¹ • (c • ev) = ev := by
    funext x
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hscaled := hi.smul c⁻¹
  erw [hcancel] at hscaled
  exact hscaled

/-- The sign of the first exchanged block contributes its central character at
minus one to the power given by the size of the second block. -/
theorem prod_adjacentLiftSigns (i j : Fin B.length) (ω : Fin B.length → F.Carrierˣ →* ℂˣ) :
    (∏ k, (ω k (adjacentLiftSigns (F := F) B i j k) : ℂ)) =
      (ω i (-1) : ℂ) ^ B.size j := by
  rw [Finset.prod_eq_single i]
  · simp only [adjacentLiftSigns, ite_true, map_pow, Units.val_pow_eq_pow_val]
  · intro k _ hki
    simp only [adjacentLiftSigns, ite_eq_right hki, pow_zero, map_one, Units.val_one]
  · simp

/-- In the swapped ordering, the contribution comes from the original second
block and has exponent equal to the original first block size. -/
theorem prod_adjacentLiftSigns_permuted (i j : Fin B.length)
    (ω : Fin B.length → F.Carrierˣ →* ℂˣ) :
    let t := Equiv.swap i j
    (∏ k, (ω (t⁻¹ k) (adjacentLiftSigns (F := F) (permutedShape B t) i j k) : ℂ)) =
      (ω j (-1) : ℂ) ^ B.size i := by
  intro t
  calc
    (∏ k, (ω (t⁻¹ k) (adjacentLiftSigns (F := F) (permutedShape B t) i j k) : ℂ)) =
        (ω (t⁻¹ i) (-1) : ℂ) ^ (permutedShape B t).size j :=
      prod_adjacentLiftSigns (F := F) (permutedShape B t) i j (fun k => ω (t⁻¹ k))
    _ = (ω j (-1) : ℂ) ^ B.size i := by
      change (ω (t⁻¹ i) (-1) : ℂ) ^ B.size (t⁻¹ j) = _
      have ht : t⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
      simp only [ht, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The square of the signed lifts acts through the scalar characters of the
two exchanged blocks, with each sign exponent given by the other block size. -/
theorem inducedEval_adjacentLift_square_mul {i j : Fin B.length}
    (hij : i.val + 1 = j.val) (π : Blocks.{uF, uV} T B)
    {ω : Fin B.length → (F.Carrierˣ →* ℂˣ)}
    (hω : letI := T.topology
      ∀ k, Classification.HasScalarCharacter (π k).representation GeneralLinear.scalar (ω k))
    (s : Fin B.length → ℂ) (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval f ((weylRepresentative (permutedShape B (Equiv.swap i j)) (Equiv.swap i j) *
        weylRepresentative B (Equiv.swap i j)) * g) =
      (∏ k, (ω k (adjacentSquareSigns (F := F) B i j k) : ℂ)) • inducedEval f g := by
  rw [weylRepresentative_adjacent_square B hij]
  refine inducedEval_blockScalar_mul T B π hω s _ (fun k => ?_) f g
  simp only [adjacentSquareSigns, pow_right_comm _ _ 2, neg_one_sq, one_pow]

end Langlands.NormalizedIntertwining
