import Langlands.Endoscopy.Principal.PinnedFixedCentralizer
import Langlands.Stabilization.Elliptic.DualModel.Connected

/-! # Full fixed points of a pinned automorphism of an adjoint complex group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme

/-- For a pinned automorphism of finite order, the fixed group of a
centre-free connected complex reductive group is connected. The displayed
image uses the whole equalizer of the automorphism and the identity. -/
def AdjointFixedStatement : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of ℂ))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (θ : p.Iso p), Subgroup.center (rationalPoints G) = ⊥ →
    IsOfFinOrder (Aut.of θ.groupIso) →
    ∀ (C : GroupScheme (Spec (CommRingCat.of ℂ))) (i : C ⟶ G),
      (endomorphismFixedSubgroup θ.groupIso.hom).IsRepresentedBy i →
      IsClosedSubgroup i → ConnectedSpace C.X.left ∧
        ∀ (n : ℕ) (R : MatrixRepresentation G (Fin n)),
          IsConnected (Set.range (R.rationalMatrix.comp (rationalPoints.map i)))

end Langlands.Stabilization.Descent.ParticularDual
