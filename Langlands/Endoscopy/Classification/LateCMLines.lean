import Langlands.Endoscopy.GlobalPacket.Blocks
import Langlands.Global.HeckeCharacterTransport
import Langlands.Automorphic.IsobaricComplexPlaceParameter
import Langlands.Automorphic.CuspidalSpectralDeterminantTwist
import Langlands.Shimura.Unitary.CMData

/-! # Rank-one globalization over the CM extension -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Automorphic Langlands.Global Langlands.Shimura Langlands.LocalFactor.Archimedean
open NumberField (IsTotallyReal IsTotallyComplex)

/-- One cuspidal line with its local factors, exact finite ramification and parameters
at complex places in the selected coordinates. -/
def Late.CMLine {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} (χ : HeckeCharacter E) (μ : GlobalPacket.FixedClass c 1) : Prop :=
  χ.IsUnitary ∧ (∀ v : {v : NumberField.InfinitePlace E // v.IsComplex},
    (∃ d : ComplexCharacterData, χ.HasComplexPlaceParameter v d) ∧
    ∀ d, χ.HasComplexPlaceParameter v d → μ.val.HasComplexPlaceParameter v [d]) ∧
  ∃ R : CuspidalOperatorRealization E 0, R.isoClass = μ.val ∧ R.HasCentralCharacter χ ∧
    ∃ P : CuspidalSpectralPresentation.{0,0} R, ∀ v,
      (v ∉ P.exceptional ↔ χ.IsUnramifiedAt v) ∧
      ∃ e : P.localFactor v ≃ₗ[ℂ] ℂ, ∀ g x,
        e ((P.localFactor v).representation g x) = (χ.finiteLocalDeterminant 1 v g : ℂ) * e x

/-- Conjugate-inverse Hecke characters of arbitrary order give distinct fixed classes
for the actual CM conjugation over the specified totally real field. -/
def LateCMLinesStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E] [CompactSpace (AdeleQuotient E)],
    let c := (cmConjugation K E).toRingEquiv
    ∃ lift : {χ : HeckeCharacter E // HeckeCharacter.comap c χ = χ⁻¹} → GlobalPacket.FixedClass c 1,
      Function.Injective lift ∧ ∀ χ, Late.CMLine χ.val (lift χ)

end Langlands.Endoscopy.Classification
