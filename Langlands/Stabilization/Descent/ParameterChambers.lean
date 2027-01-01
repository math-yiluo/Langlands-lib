import Langlands.Stabilization.Descent.ParameterPairs
import Langlands.Stabilization.Descent.ChamberParametersProof
import Langlands.Stabilization.TwistedElliptic.MWChambers
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylAmbient

/-! # The geometric chamber in stable parameter coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D}

/-- Use a direction for the actual ambient Borel of the frame. On the root
indices retain exactly the active roots on its positive side. -/
def Induced (H : Chambers M.coords) : Prop :=
  letI := EndoscopicTorus.isAffineHom_overClosure (L := L)
  ∃ ν : cocharacterLattice (GeometricRoot.geometric A.T.R.T),
    IsRegularCocharacter A.T.geomT ν ∧
    SubgroupFunctor.range A.P.b = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ A.T.geomT) ∧
    ∀ (m : A.T.Target) (a : A.T.OrbitRoot), a ∈ H.positive m ↔ a.active m ∧
      0 < latticePairing (GeometricRoot.geometric A.T.R.T) a.α ν

/-- The actions on absolute root indices, the geometric interpretation of
chamber transport, and the normalization of pairs in those chambers. -/
structure ChamberComparison (C : Comparison M) where
  H : Chambers M.coords
  induced : Induced H
  weyl : ∀ (w : A.T.weyl) n, A.T.Carries A.T n w.val → ∀ (a : A.T.OrbitRoot)
    (t u : A.T.Points), n * A.T.incl t * n⁻¹ = A.T.incl u →
      GeometricRoot.value (show A.T.OrbitRoot from H.weyl w a).α u = GeometricRoot.value a.α t
  galois : ∀ (σ : Gal F) (a : A.T.OrbitRoot), (show A.T.OrbitRoot from H.galois σ a).α =
    characterLattice.galoisRepresentation F (AlgebraicClosure F) A.T.R.T σ a.α
  carries : ∀ (w : A.T.weyl) (m n : A.T.Target) q r, A.T.Represents q m → A.T.Represents r n →
    (H.Carries w m n ↔ w.val m = n ∧ A.Aligned q r w.val)
  normalized : ∀ p : MW.Raw A D, H.Normalized (C.pair p) ↔ p.Positive
  normalize : ∀ p r : MW.Raw A D,
    H.normalize (C.pair p) = C.pair r ↔ p.SameCosets r ∧ r.Positive

/-- The descent chamber normalization is the geometric positive correction. -/
def ParameterChambersStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D} (C : Comparison M),
    Nonempty (ChamberComparison C)

end Langlands.Stabilization.Descent.PrenormParameters
