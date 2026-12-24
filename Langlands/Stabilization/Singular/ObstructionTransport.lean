import Langlands.Stabilization.Singular.ObstructionProjection
import Langlands.Stabilization.Singular.InnerNaturality
import Langlands.Stabilization.Singular.GeometricTwist
import Langlands.Stabilization.Singular.RelativeTransport

/-! # Transport of the projection in (6.5.1) through inner twists -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section

variable {F : Type} [Field F] [NumberField F]
  {P I J G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- Matching of chosen torus presentations by an inner identification. -/
def InducesCentreMap (hP : IsConnectedReductive P) (hI : IsConnectedReductive I)
    (φ : InnerIdentification P I) (L : (centreAction hP).Equiv (centreAction hI)) : Prop :=
  let a := chosenChoice F P hP
  let b := chosenChoice F I hI
  ∀ t, MatchesTori K a b φ.ψ.toBaseChangeIso t → ∀ ν : a.lattice K,
    L (a.projection K ν) = b.projection K (ν ≫ t.hom)

/-- A square of inner identifications commutes on geometric tests up to
conjugation by one point. -/
def InnerSquare (j : P ⟶ J) (i : I ⟶ G) (φ : InnerIdentification P I)
    (ψ : InnerIdentification J G) : Prop :=
  ∃ g : Lie.AffinePoints G K, ∀ (V : Over (Spec (CommRingCat.of F)))
    (a : V ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) (z : V ⟶ P.X),
    φ.ψ.toFun a z ≫ i.hom.hom = (a ≫ g) * ψ.ψ.toFun a (z ≫ j.hom.hom) * (a ≫ g)⁻¹

/-- Contravariant map of fixed components attached to the inner identification. -/
def InducesComponentMap (hP : IsConnectedReductive P) (hI : IsConnectedReductive I)
    (φ : InnerIdentification P I) (D : Components (centreAction hI) ≃* Components (centreAction hP)) : Prop :=
  ∃ L, InducesCentreMap hP hI φ L ∧ ∀ z,
    D (component (centreAction hI) z) = component (centreAction hP) (fixedDualPullback L.toIntertwiningMap z)

end

/-- The canonical map of fixed components restricts to a unique comparison of
the two obstruction groups, intertwining the two projections on characters. -/
def ObstructionTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r s : SemisimpleDatum F G) (hI : IsConnectedReductive r.I) (hI' : IsConnectedReductive s.I)
    (φ : InnerIdentification r.I s.I) (θ : InnerIdentification r.H s.H) (ψ : InnerIdentification r.J s.J),
    InnerSquare r.j s.j θ ψ →
    (∀ (l : r.I ⟶ r.H) (m : s.I ⟶ s.H), l ≫ r.j = r.i ≫ r.p → m ≫ s.j = s.i ≫ s.p →
      InnerSquare l m φ θ) →
    (∃! D, InducesComponentMap hI hI' φ D) ∧
    ∀ D, InducesComponentMap hI hI' φ D →
    ∀ (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
      (f : Components (relativeAction s.hH s.hJ s.j) ≃* Components (centreAction hI')),
    r.IsComponentComparison e → s.IsComponentComparison f →
      (∃! W : s.obstructionGroup ≃* r.obstructionGroup, ∀ x, e (W x).val = D (f x.val)) ∧
      ∀ W : s.obstructionGroup ≃* r.obstructionGroup, (∀ x, e (W x).val = D (f x.val)) →
      ∀ o : ComponentCharacters hI,
        (r.obstructionProjection e o).comp W.toMonoidHom = s.obstructionProjection f (o.comp D.toMonoidHom)

end Langlands.Stabilization.Singular
