import Langlands.Ngo.ToralTwistLinearization
import Langlands.Ngo.Hitchin.JetInterpolation

/-! # Jet interpolation for the twisted characteristic base

Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of Proposition 5.7.2,
printed p. 103, for the actual coefficient schemes `c_D`: the scalar twists by a line
bundle `D` of the quotient of the Lie algebra by the adjoint action, after the outer
twist by a torsor under a group acting through automorphisms of the root datum that
preserve the chosen simple roots.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

universe u v w z

namespace Langlands.Ngo

/-- Simultaneous jet interpolation and flat jet evaluation in large degree for the
twisted characteristic base `c_D` over a smooth proper geometrically connected curve
`X`. The group `G` over `k` is split with pinning `p`, the characteristic is good for
the base of its roots, `e` identifies its root datum with `P`, and the outer twist is a
torsor `ρ` over `X` under a group `Γ` acting on `P` through `a`, preserving the simple
roots. For a dilation `E` of the twisted toral quotient, `c_D` is the scalar twist by
`D` of the quotient with its multiplicative-group action. -/
def ToralTwistJetInterpolationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
      {P : RootDatum I M N} (e : RootPairing.Equiv p.rootDatum P)
      (X : Over (Spec (CommRingCat.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
      {Γ : Type v} [Group Γ] {ρ : EtaleRightTorsor X.left Γ} {a : Γ →* P.Aut},
      PreservesPinningBase p e a →
      ∀ {A : ToralTwist X.hom ρ a} {δ : ToralDilation k P} (E : A.Dilation δ),
        Hitchin.JetInterpolation X
            (Hitchin.twistedBundle (Hitchin.Dilation.ofGm E.baseAction)) ∧
          Hitchin.FlatJetEvaluation X
            (Hitchin.twistedBundle (Hitchin.Dilation.ofGm E.baseAction))

end Langlands.Ngo
