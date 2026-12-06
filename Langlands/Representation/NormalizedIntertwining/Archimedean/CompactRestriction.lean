import Langlands.Group.GL.TriangularParabolic
import Langlands.LinearAlgebra.TriangularUnitary
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-! # Restriction to the compact picture for archimedean block induction -/

noncomputable section

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The upper block parabolic and the unitary subgroup give an Iwasawa
factorization of the full group. -/
theorem exists_parabolic_mul_unitary (g : Langlands.GeneralLinear N F) :
    ∃ (q : B.parabolic F) (k : unitaryCompact F N),
      g = (q : Langlands.GeneralLinear N F) * (k : Langlands.GeneralLinear N F) := by
  obtain ⟨p, u, hp, hp₀, hu, hg⟩ :=
    Langlands.LinearAlgebra.TriangularUnitary.exists_upperTriangular_mul_unitary g.val
      (Units.isUnit g)
  have hp' : hp₀.unit.val.IsUpperTriangular := by rwa [IsUnit.unit_spec]
  refine ⟨⟨hp₀.unit, B.mem_parabolic_of_isUpperTriangular _ hp'⟩,
    ⟨Unitary.toUnits ⟨u, hu⟩, hu⟩, ?_⟩
  apply Units.ext
  change g.val = hp₀.unit.val * u
  rwa [IsUnit.unit_spec]

/-- The determinant factors of the inducing character are complex units. -/
theorem inducingCharacter_ne_zero (s : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter B s m ≠ 0 := by
  unfold inducingCharacter
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  exact (Shahidi.complexPower (normalizedDeterminantAbs F (B.size i))
    (s i + (blockHalfExponent B.size i : ℂ)) (m i)).ne_zero

/-- Recover a section at a parabolic times compact product from its compact
restriction and the inducing character. -/
theorem apply_parabolic_mul_unitary {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (q : B.parabolic F) (k : unitaryCompact F N) :
    f.1 ((q : Langlands.GeneralLinear N F) * (k : Langlands.GeneralLinear N F)) =
      inducingCharacter B s (B.leviProjection F q) *
        compactRestriction f k (B.leviProjection F q) := by
  have hcov : f.1 ∈ covariantFunctions π s := f.2.1.2 []
  have hq : (q : Langlands.GeneralLinear N F) =
      (B.unipotentPart F q).1.val * B.leviEmbedding F (B.leviProjection F q) :=
    congrArg Subtype.val ((B.decomposition F).symm_apply_apply q).symm
  have hu : (B.unipotentPart F q).1.val ∈ B.unipotentSubgroup F :=
    ⟨(B.unipotentPart F q).1, (B.unipotentPart F q).2, rfl⟩
  rw [hq, mul_assoc, hcov.1 _ hu]
  change _ = inducingCharacter B s (B.leviProjection F q) *
    ((inducingCharacter B s (B.leviProjection F q))⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s _), one_mul]

/-- Iwasawa factorization makes compact restriction injective. -/
theorem compactRestriction_injective {π : Blocks F B} (s : Fin B.length → ℂ) :
    Function.Injective (compactRestriction (π := π) (s := s)) := by
  intro f h hfh
  apply Subtype.ext
  funext g
  obtain ⟨q, k, rfl⟩ := exists_parabolic_mul_unitary (B := B) g
  rw [apply_parabolic_mul_unitary f, apply_parabolic_mul_unitary h, hfh]

/-- Restricting to the compact picture is an isomorphism onto its image. -/
def compactRestrictionEquivRange (π : Blocks F B) (s : Fin B.length → ℂ) :
    inducedKFinite π s ≃ₗ[ℂ] LinearMap.range (compactRestriction (π := π) (s := s)) :=
  LinearEquiv.ofInjective compactRestriction (compactRestriction_injective s)

/-- The cleared compact chart formula also gives the restriction of the value
of a meromorphic presentation. -/
theorem MeromorphicFamily.compactRestriction_value {ι : Type} [Fintype ι] {B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} (P : MeromorphicFamily π π' θ θ') (t : ι → ℂ)
    (f : inducedKFinite π (θ t)) :
    compactRestriction ((P.value t).1 f) = (P.den t)⁻¹ • P.chartNumerator t (compactRestriction f) := by
  change compactRestriction ((P.den t)⁻¹ • (P.num t).1 f) = _
  rw [map_smul, P.chart]

end Langlands.NormalizedIntertwining.Archimedean
