import Langlands.Endoscopy.MW.CentralTransport
import Langlands.GroupScheme.Reductive.SemilinearPinningCoherence

/-! # Semilinear pinned maps on geometric points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
universe u

attribute [local instance] SplitPinning.towerAffine

/-- A group isomorphism on points is induced by scalar extension followed
by an actual pinned isomorphism. -/
def SemiPin {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (σ : k ≃+* k)
    (f : rationalPoints G ≃* rationalPoints H) : Prop :=
  ∃ a : (p.baseChangeAlong σ).Iso q, ∀ x : rationalPoints G,
    rationalPoints.mapEquiv a.groupIso
      (baseChangeBasePoint (Spec.map (CommRingCat.ofHom σ.toRingHom)) G x) = f x

/-- Composition of semilinear pinned maps, and detection of a pinned linear
isomorphism by cancelling a semilinear pinned isomorphism on points. -/
def SemiPinStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G H J : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (r : SplitPinning J) (σ : k ≃+* k)
    (f : rationalPoints G ≃* rationalPoints H), SemiPin p q σ f →
    (∀ (τ : k ≃+* k) (g : rationalPoints H ≃* rationalPoints J), SemiPin q r τ g →
      SemiPin p r (σ.trans τ) (f.trans g)) ∧
    (∀ a : r.Iso p, SemiPin r q σ ((rationalPoints.mapEquiv a.groupIso).trans f)) ∧
    ∀ E : H ≅ J, SemiPin p r σ (f.trans (rationalPoints.mapEquiv E)) ↔
      ∃ a : q.Iso r, a.groupIso = E

end Langlands.Endoscopy.MW
