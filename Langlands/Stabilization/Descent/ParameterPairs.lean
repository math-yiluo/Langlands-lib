import Langlands.Stabilization.Descent.ParameterCoordinates
import Langlands.Stabilization.Descent.OrdinaryParameters
import Langlands.Stabilization.Descent.ChamberFibre

/-! # Comparing pairs and their stable quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}

/-- The same coordinates before normalization, and the induced equivalence
from positive representatives modulo conjugacy to all pairs modulo `Related`. -/
structure Comparison (M : Model A D) where
  pair : MW.Raw A D ≃ Pair M.coords
  mu : ∀ p, (pair p).mu = p.mu
  omega : ∀ p σ, ((pair p).omega σ : A.T.weyl).val = p.ω σ
  carries : ∀ p r (w : A.T.weyl), p.Carries r w.val ↔
    M.coords.act w (pair p).mu = (pair r).mu ∧ Intertwines w (pair p) (pair r)
  cosets : ∀ p r, p.SameCosets r ↔ (pair p).mu = (pair r).mu ∧
    ∀ σ, (pair r).omega σ * ((pair p).omega σ)⁻¹ ∈ M.coords.central (pair p).mu
  related : ∀ p r, p.ConjugateModulo r ↔ Related (pair p) (pair r)
  action : ∀ p σ (m : A.T.Target), p.action σ m = A.T.centralTwist D σ *
    (show A.T.Target from M.coords.act ((pair p).omega σ) (M.coords.base σ m))
  based : ∀ (p : MW.Parameter A D) q, A.T.Represents q (pair p.val).mu → BasedAction p q
  phi : MW.Stab A D ≃ StableParameters.Stab M.coords
  phi_mk : ∀ p : MW.Parameter A D, phi (Quotient.mk (MW.conjugacy A D) p) =
    (pair p.val).classOf
  phi_inv : ∀ (p : MW.Raw A D) (r : MW.Parameter A D), p.SameCosets r.val →
    phi.symm (pair p).classOf = Quotient.mk (MW.conjugacy A D) r

/-- The identification is defined on the entire parameter space. -/
def ParameterPairsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L} (M : Model A D),
    Nonempty (Comparison M)

end Langlands.Stabilization.Descent.PrenormParameters
