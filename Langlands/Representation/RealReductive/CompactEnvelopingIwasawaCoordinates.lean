import Langlands.Algebra.EnvelopingComplementaryMultiplication
import Langlands.Algebra.InducedAlgebraModuleCoordinates
import Langlands.Representation.RealReductive.CompactEnvelopingInduction
import Langlands.Representation.RealReductive.MinimalIwasawaAlgebra

/-! # Iwasawa coordinates for induction from the compact pair -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.CompactEnvelopingInduction

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean.HarishChandraPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) (hP : P.IsMinimal) (E : ModuleRep.{v, u, w} R.compactPair)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Q" => P.complexSplitNilradical

/-- In Iwasawa order the factors from the compact algebra can act on the coefficients. -/
def iwasawaCoordinates : Space E ≃ₗ[ℂ] U Q ⊗[ℂ] E.Space :=
  InducedAlgebraModule.coordinates (compactInclusion R) (coefficientAction E)
    (complementaryMulEquiv (P.complexSplitNilradical_isCompl hP)) (by
      intro a b c
      simp only [complementaryMulEquiv_tmul, map_mul, mul_assoc]
      rfl)

@[simp]
theorem iwasawaCoordinates_symm_tmul (a : U Q) (e : E.Space) :
    (iwasawaCoordinates P hP E).symm (a ⊗ₜ[ℂ] e) =
      tensor E (LieEnvelopingEquiv.map P.complexSplitNilradical.incl a) e := by
  rw [iwasawaCoordinates, InducedAlgebraModule.coordinates_symm_tmul,
    complementaryMulEquiv_tmul, map_one, mul_one]
  rfl

theorem iwasawaCoordinates_tensor_mul (a : U Q) (b : U R.kAlgebra) (e : E.Space) :
    iwasawaCoordinates P hP E
        (tensor E (LieEnvelopingEquiv.map P.complexSplitNilradical.incl a *
          compactInclusion R b) e) =
      a ⊗ₜ[ℂ] (coefficientAction E b e) := by
  have h := complementaryMulEquiv_tmul (P.complexSplitNilradical_isCompl hP) a b
  change complementaryMulEquiv (P.complexSplitNilradical_isCompl hP) (a ⊗ₜ[ℂ] b) =
    LieEnvelopingEquiv.map P.complexSplitNilradical.incl a * compactInclusion R b at h
  rw [← h, iwasawaCoordinates]
  exact InducedAlgebraModule.coordinates_tensor _ _ _ _ a b e

/-- The left action of the Iwasawa enveloping algebra multiplies the first factor. -/
theorem iwasawaCoordinates_envelopingAction (a : U Q) (x : Space E) :
    iwasawaCoordinates P hP E
        (envelopingAction E (LieEnvelopingEquiv.map P.complexSplitNilradical.incl a) x) =
      TensorProduct.map (Algebra.lmul ℂ (U Q) a) LinearMap.id (iwasawaCoordinates P hP E x) := by
  obtain ⟨y, rfl⟩ := (iwasawaCoordinates P hP E).symm.surjective x
  simp only [LinearEquiv.apply_symm_apply]
  induction y using TensorProduct.inductionOn with
  | tmul b e =>
      rw [iwasawaCoordinates_symm_tmul, envelopingAction_tensor, ← map_mul,
        ← iwasawaCoordinates_symm_tmul P hP E, LinearEquiv.apply_symm_apply,
        TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
  | add y z hy hz => simp only [map_add, hy, hz]

end Langlands.RealReductive.CompactEnvelopingInduction
