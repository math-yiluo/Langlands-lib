import Langlands.Stabilization.Local.PadicNorm
import Langlands.Weil.Local.FiniteGaloisReciprocity

noncomputable section

namespace Langlands.Stabilization.Local.PadicSplitting

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms
open Weil.Local LocalFactor.RankOne LocalClassField WeilLocalization

universe u v

/-- The restriction of a twisted class to a splitting field gives a field
character. After a finite abelian extension it has unramified fixed coordinates,
also over every further finite extension. -/
def Statement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F K : PadicField.{u} p)
    (f : F.Carrier →ₐ[Padic p] K.Carrier),
    letI := extensionAlgebra F K f
    ∀ (h : IsGalois F.Carrier K.Carrier) (e : ReciprocityCandidate K),
      GeometricWeilReciprocityRelation K K.canonicalTopologicalData e →
    ∀ {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
      (σ : (K.Carrier ≃ₐ[F.Carrier] K.Carrier) →* D.datum.Aut)
      (hσ : ∀ g, Commute (σ g) θ.val)
      (x : H10 (terms D θ σ hσ) (finiteGaloisQuotient F K f h).toMonoidHom),
      letI := K.canonicalTopologicalData.topology
      ∃ (χ : K.Carrierˣ →ₜ* First D θ) (φ : ℂˣ →ₜ* First D θ)
        (E : IntermediateField K.Carrier (AlgebraicClosure K.Carrier)),
        (∀ k, character x k = χ (finiteGaloisKernelReciprocity F K f h e k)) ∧
        (∀ (g : K.Carrier ≃ₐ[F.Carrier] K.Carrier) b, χ (Units.mapEquiv g.toRingEquiv.toMulEquiv b) =
          (terms D θ σ hσ).first g (χ b)) ∧
        (∀ b, (terms D θ σ hσ).d (χ b) = 1) ∧
        (∀ g b, (terms D θ σ hσ).first g (φ b) = φ b) ∧
        (∀ b, (terms D θ σ hσ).d (φ b) = 1) ∧
        FiniteDimensional K.Carrier E ∧ IsAbelianGalois K.Carrier E ∧
        IsGalois F.Carrier (E.restrictScalars F.Carrier) ∧
        ∀ (L : PadicField.{v} p) (g : K.Carrier →ₐ[Padic p] L.Carrier),
          letI := extensionAlgebra K L g
          Nonempty (E →ₐ[K.Carrier] L.Carrier) →
          ∀ eL : ReciprocityCandidate L,
            GeometricWeilReciprocityRelation L L.canonicalTopologicalData eL →
            letI := L.canonicalTopologicalData.topology
            ∃ η : L.Carrierˣ →ₜ* ℂˣ,
              (∀ b ∈ L.canonicalTopologicalData.unitSubgroup, η b = 1) ∧
              ∀ y, character x (finiteGaloisQuotientKernelEquiv F K f h
                (extensionWeilMap K L g y)) = φ (η (reciprocityUnits L eL y)⁻¹)

end Langlands.Stabilization.Local.PadicSplitting
