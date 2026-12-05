import Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberProof
import Langlands.Automorphic.Unramified.InducedEulerGaloisInvariance

/-! # The cuspidal fibre on a common spherical tail -/

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Global Global.AdelicFunctoriality Langlands.Unramified
open CuspidalOperatorRealization

universe uF uE uI uW

/-- In a family of cuspidal presentations with a common tail of defined induced
Euler polynomials, the fibre of a reference term consists of the Galois
conjugates occurring in the family. For an injective family of classes the
fibre is finite. -/
def CuspidalInducedEulerTailFibreStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient E)] (r : ℕ)
    (S : Finset (FinitePlace F)) (I : Type uI) (T : I → CuspidalOperatorRealization E r)
    (P : ∀ i, CuspidalSpectralPresentation.{uE, uW} (T i)) (i₀ : I)
    (h : ∀ i (p : FinitePlace F), p ∉ S →
      ∀ w : FinitePlacesAbove E p, w.1 ∉ (P i).spectralSystem.exceptional),
    let tailFibre (i : I) := ∀ p : FinitePlace F, ∀ hp : p ∉ S,
      (P i₀).spectralSystem.inducedEulerPolynomial p (h i₀ p hp) =
        (P i).spectralSystem.inducedEulerPolynomial p (h i p hp)
    (∀ i, tailFibre i ↔ ∃ σ : E ≃ₐ[F] E, (T i₀).isoClass.IsGaloisConjugate σ (T i).isoClass) ∧
    (Function.Injective (fun i => (T i).isoClass) → Finite {i : I // tailFibre i})

theorem cuspidalInducedEulerTailFibre : CuspidalInducedEulerTailFibreStatement.{uF, uE, uI, uW} := by
  intro F E _ _ _ _ _ _ _ r S I T P i₀ h tailFibre
  have hOrbit (i : I) : tailFibre i ↔
      ∃ σ : E ≃ₐ[F] E, (T i₀).isoClass.IsGaloisConjugate σ (T i).isoClass := by
    constructor
    · intro hi
      apply inducedEulerCuspidalFiber F E (T i₀) (T i) (P i₀) (P i)
      filter_upwards [S.eventually_cofinite_notMem] with p hp
      exact ⟨h i₀ p hp, h i p hp, hi p hp⟩
    · rintro ⟨σ, hσ⟩ p hp
      exact inducedEulerGaloisInvariance (P i₀) (P i) σ hσ p (h i₀ p hp) (h i p hp)
  refine ⟨hOrbit, fun hinj => ?_⟩
  classical
  let conjugate := fun σ : E ≃ₐ[F] E => IsoClass.galoisConj σ (T i₀).isoClass
  have : Finite (Set.range conjugate) := (Set.finite_range conjugate).to_subtype
  have hmem (i : {i : I // tailFibre i}) : (T i.1).isoClass ∈ Set.range conjugate := by
    obtain ⟨σ, hσ⟩ := (hOrbit i.1).mp i.2
    exact ⟨σ, (IsoClass.isGaloisConjugate_iff σ _ _ |>.mp hσ).symm⟩
  apply Finite.of_injective (fun i : {i : I // tailFibre i} =>
    (⟨(T i.1).isoClass, hmem i⟩ : Set.range conjugate))
  intro i j hij
  exact Subtype.ext (hinj (congrArg Subtype.val hij))

end Langlands.Automorphic.Unramified
