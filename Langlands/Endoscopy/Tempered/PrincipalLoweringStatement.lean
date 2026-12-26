import Langlands.Ngo.PrincipalAction
import Langlands.GroupScheme.Reductive.BasedRootDatumProjection

/-! # The principal triple with prescribed opposite simple-root coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u

/-- Rescale the raising pinning by the simple-coroot coefficients of twice the
rho cocharacter and by the pairing values to get the prescribed lowering sum. -/
def PrincipalLoweringStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    ∃ c : p.base.support → ℤ,
      (∀ a : p.base.support, 0 < c a) ∧
      (∑ a : p.base.support, c a • p.rootDatum.coroot a = principalCocharacter p) ∧
      (∀ (θ : p.rootDatum.Aut) (_ : θ ∈ p.basedRootDatumAut) (a d : p.base.support),
        θ.indexEquiv a = d → c a = c d) ∧
      ∀ (b : p.base.support → K) (_ : ∀ a, b a ≠ 0)
        (t : RootPinning p.inclusion p.rootDatum p.base),
        (∀ a : p.base.support, t.rootVector a = ((c a : K) * b a) • p.pinning.rootVector a) →
        ∀ y : p.base.support → Additive (lieKernel G K),
          (∀ a : p.base.support, y a ∈ weightSpace p.inclusion (-p.rootDatum.root a)) →
          (∀ a : p.base.support, ⁅p.pinning.rootVector a, y a⁆ = Lie.cocharacterLieVector
            (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)) →
          principalMinus {p with pinning := t} = ∑ a, (b a)⁻¹ • y a

end Langlands.Endoscopy.Tempered
