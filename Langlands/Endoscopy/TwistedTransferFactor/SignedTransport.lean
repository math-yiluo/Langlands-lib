import Langlands.Endoscopy.TwistedTransferFactor.NormIndices
import Langlands.Endoscopy.TransferFactor.ChiEmbedding

/-! # Transport of χ-data through a signed injection -/

noncomputable section
open Classical
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor

universe u v w z y

/-- Recover the index of an image root. Values off the image are immaterial. -/
def indexBack {U : Type u} {V : Type v} [Nonempty U] (R : Finset U) (m : U → ℕ) (f : U → V) :
    V → U := Function.invFunOn f ↑(indexSupport R m)

/-- Transport χ-data on the root fields and Weil group, and choices of representatives
for the signed orbits and the two coset spaces in the Langlands–Shelstad construction. -/
def SignedTransportStatement : Prop :=
  ∀ {F : Type w} {K : Type z} [Field F] [Field K] [Algebra F K]
    {U : Type u} {V : Type v} [AddCommGroup U] [AddCommGroup V]
    {ρ : Representation ℤ (K ≃ₐ[F] K) U} {τ : Representation ℤ (K ≃ₐ[F] K) V}
    {R : Finset U} {m : U → ℕ} {f : U → V}, SignedIndex ρ τ R m f →
    ∀ {W : Type y} [Group W] (q : W →* (K ≃ₐ[F] K)),
    let b := indexBack R m f
    let I := indexImage R m f
    (∀ x ∈ indexSupport R m, b (f x) = x ∧
      rootFieldUnits τ (f x) = rootFieldUnits ρ x ∧
      pmRootFieldUnits τ (f x) = pmRootFieldUnits ρ x ∧
      plusStabilizer q τ (f x) = plusStabilizer q ρ x ∧
      pmStabilizer q τ (f x) = pmStabilizer q ρ x) ∧
    (∀ χ, IsChiDatum ρ R χ → IsChiDatum τ I (χ ∘ b)) ∧
    (∀ χ, IsWeilChiDatum q ρ R χ → IsWeilChiDatum q τ I (χ ∘ b)) ∧
    ∀ Λ S v₀ v₁, IsChiChoice q ρ R Λ S v₀ v₁ →
      IsChiChoice q τ I (indexImage Λ m f) (S ∘ b) (v₀ ∘ b) (v₁ ∘ b)

end Langlands.Endoscopy.TwistedTransferFactor
