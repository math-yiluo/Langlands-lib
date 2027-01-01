import Langlands.Stabilization.Descent.DescentGeometry
import Langlands.Stabilization.Descent.DescentRootFolding

/-! # The Weyl-corrected Galois action before chamber adjustment -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricRoot StableParameters

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {I : TwistedInnerForm θ L}

/-- Correct the action using the Weyl value of the supplied raw pair.
The maps on both tori act on cocharacters in the forward direction. -/
structure AmbientAction (M : PrenormParameters.Model A I) (p : Pair M.coords) (Q : A.T.Geom) where
  gal : DescentStrict.Gal F →* Equiv.Perm A.T.OrbitRoot
  fixed : DescentStrict.Gal F →* (Adelic.X A.T.Usc ≃ₗ[ℤ] Adelic.X A.T.Usc)
  quotient : DescentStrict.Gal F →* (Adelic.X A.T.coinv ≃ₗ[ℤ] Adelic.X A.T.coinv)
  acts : ∀ (σ : DescentStrict.Gal F) n, A.T.Carries A.T n (p.omega σ).val →
    ∀ (x y : A.T.Points), n * A.T.incl x * n⁻¹ = A.T.incl y →
    ∀ a, value (gal σ a).α y = value (Q.galOrbit σ a).α x
  commutes : ∀ (σ : DescentStrict.Gal F) j,
    gal σ (Q.orbitOf (Q.σ j)) = Q.orbitOf (Q.σ (Q.idx (gal σ (Q.orbitOf j)).toRoot))
  cartan : ∀ σ a b, Fold.cartan (gal σ a) (gal σ b) = Fold.cartan a b
  active : ∀ σ a, (gal σ a).active p.mu ↔ a.active p.mu
  first : ∀ σ (a : A.T.OrbitRoot), fixed σ a.prePair.2 = (gal σ a).prePair.2
  second : ∀ σ (a : A.T.OrbitRoot), quotient σ a.endoPair.2 = (gal σ a).endoPair.2
  project : ∀ σ y, quotient σ (Fold.project A.T y) = Fold.project A.T (fixed σ y)

end DescentGeometry

open DescentGeometry

/-- Existence for every raw pair. The action on roots is independent
of all normalizer representatives. -/
def DescentAmbientActionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {I : TwistedInnerForm θ L}
    (M : PrenormParameters.Model A I) (p : Pair M.coords) (Q : A.T.Geom),
    Nonempty (AmbientAction M p Q) ∧ ∀ U V : AmbientAction M p Q, U.gal = V.gal

end Langlands.Stabilization.Descent
