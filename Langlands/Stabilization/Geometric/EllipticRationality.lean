import Langlands.Stabilization.Geometric.EllipticDetection
import Langlands.Stabilization.Geometric.CoefficientCase

/-! # Global classes in the extended elliptic domains -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-- A tuple of local points geometrically conjugate to the localizations
of a single point of the quasi-split inner form. -/
def GlobalQuasiSplitTwist.MatchesPoint (t : GlobalQuasiSplitTwist G)
    (x : t.star.points) (S : Finset (Place F)) (y : G.Points S) : Prop :=
  ∀ v : S, (t.localTwist v.val).enlarged.GeometricallyConjugate
    (i := some (y.1 v)) (j := (t.enlargedMap v.val).index none)
    (y.2 v) (((t.enlargedMap v.val).component none).onPoints x)

/-- A semisimple part containing the localization of a global point, or
a tuple matching a global point on a quasi-split inner form. -/
def GlobalCentralTorus.Character.GlobalPart (ζ : Z.Character) (S : Finset (Place F))
    (p : ζ.Part S) : Prop :=
  (∃ (i : G.Index) (x : (G.component i).points),
    (⟨G.indices S i, G.rationalAt S i x⟩ : G.Points S) ∈ ζ.locus S p) ∨
  ∃ (t : GlobalQuasiSplitTwist G) (x : t.star.points) (y : G.Points S),
    y ∈ ζ.locus S p ∧ t.MatchesPoint x S y

/-- Compatibility of the local image on stable auxiliary indices with
global classes. This concerns all such images, independently of the
coefficient recursion or the admissibility of the indices. -/
def AuxiliaryTransfer.PreservesGlobalParts (E : AuxiliaryTransfer D) : Prop :=
  ∀ (d : ↥E.basis.Δ) (δ : D.ΔE), E.image d = some δ →
    E.character.GlobalPart S d.val.1 → ζ.GlobalPart S δ.1

/-- Every extended elliptic index lies over a global part. -/
def CoefficientFamilies.GlobalEllipticParts (C : CoefficientFamilies D) : Prop :=
  (∀ δ ∈ C.ΔEell, ζ.GlobalPart S δ.1) ∧ ∀ γ ∈ C.ΓEell, ζ.GlobalPart S γ.1

/-- Propagation of global classes by the induction of §7, with the
arithmetic consequence for admissible replacement. -/
def EllipticRationalityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F],
    (∀ (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character)
      (S : Finset (Place F)) (p : ζ.Part S), ζ.GlobalPart S p →
      ∃ a : Polynomial F, G.weylTuple S '' ζ.locus S p = {localizePolynomial F S a}) ∧
    ∀ R : Set (CoefficientCase.{u,v,w,r} F), CoefficientCase.ClosedUnderAuxiliaries R →
      (∀ A ∈ R, ∀ e, (A.C.proper.aux e).PreservesGlobalParts) →
      ∀ A ∈ R, A.C.GlobalEllipticParts ∧ A.C.EllipticImagePolynomials ∧
        (A.C.EllipticInputs →
          ∀ p ∈ A.C.activeEllipticParts, A.ζ.RationalAdmissible A.V p)

end Langlands.Stabilization.Geometric
