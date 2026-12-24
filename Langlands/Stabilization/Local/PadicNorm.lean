import Langlands.Stabilization.Local.TwistedTerms
import Langlands.ClassFieldTheory.Local.NormStatement
import Langlands.ClassFieldTheory.Local.Units

/-! # The local abelian extension for the p-adic splitting character -/

namespace Langlands.Stabilization.Local.PadicNorm

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms

universe u

/-- In the p-adic case of Mœglin–Waldspurger X.9, an equivariant splitting
character becomes unramified in fixed coordinates on the norm group of an
abelian extension which is Galois over the original field. -/
def Statement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F K : PadicField.{u} p) [Algebra F.Carrier K.Carrier]
    [IsScalarTower (Padic p) F.Carrier K.Carrier] [FiniteDimensional F.Carrier K.Carrier]
    [IsGalois F.Carrier K.Carrier]
    {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
    (σ : (K.Carrier ≃ₐ[F.Carrier] K.Carrier) →* D.datum.Aut)
    (hσ : ∀ g, Commute (σ g) θ.val),
    letI := K.canonicalTopologicalData.topology
    ∀ χ : K.Carrierˣ →ₜ* First D θ,
      (∀ (g : K.Carrier ≃ₐ[F.Carrier] K.Carrier) b, χ (Units.mapEquiv g.toRingEquiv.toMulEquiv b) =
        (terms D θ σ hσ).first g (χ b)) →
      (∀ b, (terms D θ σ hσ).d (χ b) = 1) →
      ∃ (φ : ℂˣ →ₜ* First D θ) (η : K.Carrierˣ →ₜ* ℂˣ),
        (∀ g b, (terms D θ σ hσ).first g (φ b) = φ b) ∧
        (∀ b, (terms D θ σ hσ).d (φ b) = 1) ∧
        (∀ b ∈ K.canonicalTopologicalData.unitSubgroup, η b = 1) ∧
        ∃ E : IntermediateField K.Carrier (AlgebraicClosure K.Carrier),
          FiniteDimensional K.Carrier E ∧ IsAbelianGalois K.Carrier E ∧
          IsGalois F.Carrier (E.restrictScalars F.Carrier) ∧
          ∀ b : K.Carrierˣ, b ∈ (Units.map (Algebra.norm K.Carrier (S := E))).range ↔
            χ b = φ (η b)

end Langlands.Stabilization.Local.PadicNorm
