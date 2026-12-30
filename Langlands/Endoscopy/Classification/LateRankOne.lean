import Langlands.Endoscopy.GlobalPacket.Blocks
import Langlands.Global.HeckeCharacterTransport
import Langlands.Automorphic.CuspidalSpectralDeterminantTwist

/-! # Rank-one cuspidal blocks for auxiliary characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Automorphic Langlands.Global

/-- A simultaneous choice of distinct fixed classes with actual cuspidal representatives,
the prescribed central characters and scalar local actions at every finite place. -/
def Late.RankOneLifts {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (c : K ≃+* K) (S : HeckeCharacter K → Prop) : Prop :=
  ∃ lift : {χ : HeckeCharacter K // S χ} → GlobalPacket.FixedClass c 1,
    Function.Injective lift ∧ ∀ χ, ∃ R : CuspidalOperatorRealization K 0,
      R.isoClass = (lift χ).val ∧ R.HasCentralCharacter χ.val ∧
      ∃ P : CuspidalSpectralPresentation.{0,0} R, ∀ v,
        ∃ e : P.localFactor v ≃ₗ[ℂ] ℂ, ∀ g x,
          e ((P.localFactor v).representation g x) =
            (χ.val.finiteLocalDeterminant 1 v g : ℂ) * e x

/-- Finite-order conjugate-inverse characters give fixed rank-one blocks. For ordinary
self-duality the construction applies to all characters of order dividing two. -/
def LateRankOneStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)],
    (∀ c : K ≃+* K, Late.RankOneLifts c
      (fun χ => χ.HasFiniteOrder ∧ HeckeCharacter.comap c χ = χ⁻¹)) ∧
    Late.RankOneLifts (RingEquiv.refl K) (fun χ => χ ^ 2 = 1)

end Langlands.Endoscopy.Classification
