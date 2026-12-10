import Langlands.Representation.NormalizedIntertwining.SegmentRunReachable
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy

/-!
# Restricted presentations regular at a point of an affine parameter family

For an affine map `θ : ℂ^κ → ℂ^{B.length}` of parameters (`κ` finite) with integral linear
part, a normalized operator `N(σ, π, ·)` of irreducible unitarizable square-integrable blocks
whose inversion gaps at `θ t₀` have real parts `> -1` has a restricted presentation along `θ`
regular at `t₀` (`normalizedHolomorphic_of_neg_one_lt` and the affine restriction). Instances: every permutation of the datum `w₁ (δ, λ(t))` under
hypothesis (a) of the range statement.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Generic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "𝕋" => F.canonicalTopologicalData

/-- A restricted presentation regular at `t₀` along an affine map `θ` on `ℂ^κ` with integral
linear part, from the gaps of the inversions at `θ t₀`. -/
theorem exists_restricted_of_neg_one_lt (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} 𝕋 B)
    (hπ : ∀ k, letI := (𝕋).topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        IsUnitarizable (π k).representation ∧ (𝕋).IsSquareIntegrable (π k).representation)
    (σ : Equiv.Perm (Fin B.length)) {κ : Type} [Fintype κ]
    (θ : (κ → ℂ) → Fin B.length → ℂ) (c : Fin B.length → ℂ) (nθ : Fin B.length → κ → ℤ)
    (hθ : ∀ t, θ t = fun i => c i + ∑ l, (nθ i l : ℂ) * t l) (t₀ : κ → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, -1 < (θ t₀ ij.1 - θ t₀ ij.2).re) :
    ∃ Z : RationalFamily π (permutedBlocks σ π) θ (fun t => permutedParameter σ (θ t)),
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ Z ∧ Z.IsRegularAt t₀ := by
  obtain ⟨P, hP, hreg⟩ := normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν π hπ σ (θ t₀) hs
  refine ⟨P.affineRestrict θ c nθ hθ ⟨t₀, hreg⟩, ⟨P, hP, P.isRestrictionOf_affineRestrict _ _ _ _ _⟩,
    ?_⟩
  rw [RationalFamily.IsRegularAt, RationalFamily.denAt_affineRestrict]
  exact hreg

end Generic

section Segment

variable {m : ℕ} (n k : Fin m → ℕ)

/-- The coefficient of `t l` in the parameter of the segment datum permuted by `w₁`. -/
def segLineCoeff (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
    (q : Fin (permutedShape (segmentShape n k) w₁).length) (l : Fin m) : ℤ :=
  if l = ((segmentPosition k).symm (w₁⁻¹ q)).1 then 1 else 0

/-- The constant term of the parameter of the segment datum permuted by `w₁`. -/
def segLineConst (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
    (q : Fin (permutedShape (segmentShape n k) w₁).length) : ℂ :=
  (((k ((segmentPosition k).symm (w₁⁻¹ q)).1 : ℝ) / 2 -
    (((segmentPosition k).symm (w₁⁻¹ q)).2 : ℕ) : ℝ) : ℂ)

theorem segLine_affine (w₁ : Equiv.Perm (Fin (segmentShape n k).length)) (t : Fin m → ℂ) :
    permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t) =
      fun q => segLineConst n k w₁ q + ∑ l, (segLineCoeff n k w₁ q l : ℂ) * t l := by
  funext q
  simp only [segLineConst, segLineCoeff, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "𝕋" => F.canonicalTopologicalData

/-- Under hypothesis (a), every normalized operator on the datum `w₁ (δ, λ(t))` has a
restricted presentation along `t ↦ w₁ λ(t)` (`t ∈ ℂ^m`) regular at `t₀`. -/
theorem exists_segLine_restricted (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (π : letI := (𝕋).topology;
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
    (x : Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length)) (t₀ : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (permutedShape (segmentShape n k) w₁).length, j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₁ -
        permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₂).re) :
    ∃ Z : RationalFamily (permutedBlocks w₁ (segmentBlocks 𝕋 k π))
        (permutedBlocks x (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
        (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))
        (fun t => permutedParameter x
          (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))),
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν x
          (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
        (fun t => permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) Z ∧
      Z.IsRegularAt t₀ :=
  exists_restricted_of_neg_one_lt.{uF, uV} ψ ν hcoc htemp (permutedBlocks w₁ (segmentBlocks 𝕋 k π))
    (fun _ => hπ _) x _ (segLineConst n k w₁) (segLineCoeff n k w₁) (segLine_affine n k w₁) t₀
    (fun _ hij => ha _ _ ((mem_permutationInversions_iff _ _ _).mp hij).1)

end Segment

end Langlands.NormalizedIntertwining
