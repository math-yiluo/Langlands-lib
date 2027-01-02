import Langlands.Stabilization.Descent.ParticularExtension
import Langlands.Stabilization.Descent.DescentAmbientAction
import Langlands.Stabilization.Descent.DescentFoldCovers
import Langlands.Stabilization.Elliptic.DualRealization.Pinning

/-! # Normalizer lifts from the action on the ambient derived cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricRoot StableParameters DescentGeometry
open Elliptic DualRealization Endoscopy.Generic Endoscopy.Weighted Nonstandard
open ParticularAdjoint ParticularExtension

namespace ParticularNormalizer

variable {F : Type} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}
  {H G : Pinned F} (P : Fold.Placement H T.Usc) (X : DiagramDerivedCover G H)

/-- All signed roots of the neutral centralizer, with their integral coroots. -/
def Ambient (m : T.Target) : Prop :=
  Set.range P.pair = EndoscopicTorus.OrbitRoot.prePair '' {a | a.active m}

/-- The raw action on the cover differs from the rational torus action
by a Weyl element. The formula uses the forward map on cocharacters. -/
def Weyl [NumberField F] {J : GroupScheme (Spec (CommRingCat.of F))} {θ : J ≅ J}
    {A : MW.Frame L} {I : TwistedInnerForm θ L} {M : PrenormParameters.Model A I}
    {q : Pair M.coords} {Q : A.T.Geom} (U : AmbientAction M q Q)
    (P₀ : Fold.Placement H A.T.Usc) (X₀ : DiagramDerivedCover G H) : Prop :=
  ∀ σ : DescentStrict.Gal F, ∃ w ∈ G.pin.toSplitPinning.rootDatum.weylGroup,
    ∀ y : G.datum.Y, P₀.via X₀ (w.coweightEquiv
      (cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) G.pin.torus σ y)) =
        U.fixed σ (P₀.via X₀ y)

end ParticularNormalizer

open ParticularNormalizer

/-- One matrix chart on the whole active lattice, for all raw pairs above
the same torus parameter. Every Weyl correction gives lifts in this chart. -/
def ParticularNormalizerStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {A : MW.Frame L} (m : A.T.Target) {H G : Pinned F}
    (P : Fold.Placement H A.T.Usc) (X : DiagramDerivedCover G H), Ambient P m →
    ∃ hG : IsConnectedReductive G.group, ∃ hT : IsMaximalTorus G.pin.inclusion,
    let a := choiceOfTorus hG G.pin.torus G.pin.inclusion hT
    ∃ e : G.datum.Y ≃ₗ[ℤ] ↥(Lattice m), (∀ y, (e y).val = P.via X y) ∧
    ∀ {D : MatrixLGroup (DescentStrict.Gal F)} (B : DualModel F G.group D)
      {W : Type} [Group W] [TopologicalSpace W] (f : W →ₜ* DescentStrict.Gal F),
    ∃ C : Chart m (D.weilPullback f.toMonoidHom), Regular C ∧
      (∀ s, C.embed s = B.embed a (s.comp e.toLinearMap.toAddMonoidHom.toMultiplicative)) ∧
      ∀ {J : GroupScheme (Spec (CommRingCat.of F))} {θ : J ≅ J}
        {I : TwistedInnerForm θ L} {M : PrenormParameters.Model A I}
        {q : Pair M.coords} {Q : A.T.Geom} (U : AmbientAction M q Q),
        q.mu = m → Weyl U P X →
        let ρ := U.gal.comp f.toMonoidHom
        (∀ w b, (ρ w b).active m ↔ b.active m) ∧ (∃ g, Lifts C ρ g) ∧
        ∀ t : TorusDualPoints A.T.choice,
          (∀ w, Transports ρ w (π m t) (π m t)) ↔
          ∀ w (b : A.T.OrbitRoot), b.active m →
            t (ofAdd (((ρ w b).toRoot.scale • (ρ w b).toRoot.corootSum) ≫
              geomTorusMap A.T.R.r)) =
            t (ofAdd ((b.toRoot.scale • b.toRoot.corootSum) ≫ geomTorusMap A.T.R.r))

end Langlands.Stabilization.Descent
