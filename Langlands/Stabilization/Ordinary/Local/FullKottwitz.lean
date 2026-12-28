import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.Stabilization.Ordinary.Local.FibreLabel
import Langlands.Stabilization.Ordinary.Local.FullCompletion

/-! # The Kottwitz group at a full finite place -/

open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Galois Langlands.Stabilization.Elliptic

namespace Langlands.Stabilization.Ordinary.Local

/-- At a full place of a field splitting the elliptic torus, restriction to
its preimage in the simply connected cover identifies local labels with
the global Kottwitz group. Every global obstruction character then has a
unique cancelling local character. -/
def FullKottwitzStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
    [IsGalois F E] (P : FullCompletion F E) {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G), IsEllipticTorus a →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj a.torus).toGrp →
    let d := decompositionMonoidHom (P.v.adicCompletion F) ((PlaceEmbeddings.standard F).finite P.v)
    let ρ := (torusAction a).comp d
    let Y := (a.corootMap (AlgebraicClosure F)).range
    Function.Surjective (torusToKottwitz a) ∧
    ∃ e : FibreLabel.Kappa ρ Y ≃* kottwitzGroup a,
      (∀ t, (e (FibreLabel.label ρ Y t)).val.val = toScDual a t.val) ∧
      ∀ χ : kottwitzGroup a →* ℂˣ, ∃! ψ : FibreLabel.Kappa ρ Y →* ℂˣ,
        ∀ κ, χ κ * ψ (e.symm κ) = 1

end Langlands.Stabilization.Ordinary.Local
