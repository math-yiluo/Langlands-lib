import Langlands.Stabilization.Elliptic.EllipticTriple

/-! # A central cocycle from an element of the Kottwitz group -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data Galois NumberField IsDedekindDomain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PairLift

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The contragredient action on points of the complex dual torus. -/
def act (a : Choice F G) (σ : Gal(AlgebraicClosure F/F)) (u : TorusDualPoints a) :
    TorusDualPoints a := u.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative

/-- The matrix of the quotient of a lift by its Galois translate. This order
of the factors gives the convention `s x s⁻¹ = c(σ) x`. -/
def cocycle (M : DualModel F G L) (a : Choice F G) (u : TorusDualPoints a)
    (σ : Gal(AlgebraicClosure F/F)) : ComplexGL L.n := M.embed a (u * (act a σ u)⁻¹)

end PairLift

/-- With the centrality criterion on a dual torus, an element of the Kottwitz
subgroup lifts to a point defining a locally trivial central cocycle. -/
def PairCocycleStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (a : Choice F G),
    (∀ v : TorusDualPoints a, toScDual a v = 1 → M.embed a v ∈ Endoscopy.Data.center L) →
    ∀ κ : kottwitzGroup a, ∃ u : TorusDualPoints a, toScDual a u = κ.val.val ∧
      IsCocycle L (PairLift.cocycle M a u) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), IsLocallyTrivialAt L (PairLift.cocycle M a u)
        (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v))) ∧
      (∀ w : {w : InfinitePlace F // w.IsReal}, IsLocallyTrivialAt L (PairLift.cocycle M a u)
        (decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1)))

end Langlands.Stabilization.Elliptic
