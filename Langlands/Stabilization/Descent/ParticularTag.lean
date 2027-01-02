import Langlands.Stabilization.Descent.ParticularProjection
import Langlands.Stabilization.Descent.ParticularLiftComparison
import Langlands.Stabilization.Descent.ParticularDual
import Langlands.Stabilization.Descent.DescentWeylPosition

/-! # Comparison of the two normalizers at a torus position -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GroupScheme.AlgebraicFundamentalGroup GeometricCoefficients
open TwistedElliptic Elliptic StableParameters DescentRefinement DescentGeometry
open ParticularLift ParticularProjection Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data

universe u

namespace ParticularTag

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {C : Coordinates F}
  {L : QuasiSplitChart F} {T : EndoscopicTorus L} {N : T.MatrixTwist X.L.n}

/-- Read the Weyl value in the actual parameter model. -/
def read (A : Framed X C) (w : C.W) : A.frame.T.weyl :=
  cast (congrArg Coordinates.W A.source) w

/-- Contragredient action of a geometric normalizer, without the correction. -/
def pull {w : T.weyl} (r : WeylPosition X N w) (z : TorusDualPoints T.choice) :
    TorusDualPoints T.choice :=
  dualPullback T.choice T.choice r.e.inv z

/-- Contragredient action before the Weyl shift. -/
def galois (T : EndoscopicTorus L) (σ : Field.absoluteGaloisGroup F)
    (z : TorusDualPoints T.choice) : TorusDualPoints T.choice :=
  z.comp (torusAction T.choice σ⁻¹).toAddMonoidHom.toMultiplicative

/-- Agreement on the twist-fixed integral cocharacters. -/
def Agree (T : EndoscopicTorus L) (z t : TorusDualPoints T.choice) : Prop :=
  ∀ y : Adelic.X T.R.T, T.twistX y = y → z (ofAdd y) = t (ofAdd y)

/-- Normalizers in the maximal datum for the same torus actions. -/
structure Parent (M : ParticularDual.Maximal X) (P : ∀ w, WeylPosition X N w) : Prop where
  weyl : ∀ w, ∃ g ∈ M.D.datum.dual, ∀ z, g * N.j z * g⁻¹ = N.j (pull (P w) z)
  shift : ∀ v : X.base.W, ∃ g, (g, v) ∈ M.D.datum.group ∧
    ∀ z, g * N.j z * g⁻¹ = N.j (galois T (X.base.projection v) z)

variable {V : Finset (Place F)} {E : Expansion.{u} F V} {j : E.family.J}
  (A : Framed (E.S.input E.i).X E.C)
  {B : A.frame.T.MatrixTwist (E.S.input E.i).X.L.n}

/-- The child normalizers in the base position. The shift can differ by
left multiplication by a child Weyl element. -/
structure Child (P : ∀ w, WeylPosition (E.S.input E.i).X B w) (a : Position E B j) : Prop where
  weyl : ∀ u, ∃ g ∈ (E.family.datum j).datum.dual, ∀ z,
    (a.x * g * a.x⁻¹) * B.j z * (a.x * g * a.x⁻¹)⁻¹ =
      B.j (pull (P (read A ((E.P.norm E.i j).weyl u))) z)
  shift : ∀ v : (E.S.input E.i).X.base.W, ∃ u g,
    (g, v) ∈ (E.family.datum j).datum.group ∧ ∀ z,
    let f := E.P.norm E.i j
    let σ := (E.S.input E.i).X.base.projection v
    (a.x * g * a.x⁻¹) * B.j z * (a.x * g * a.x⁻¹)⁻¹ =
      B.j (pull (P (read A (f.weyl u))) (pull (P (read A (f.shift σ))) (galois A.frame.T σ z)))

end ParticularTag

open ParticularTag

/-- The maximal datum removes the torus correction on fixed cocharacters.
At a child position both its Weyl subgroup and its shifted Galois action
preserve the restricted character. -/
def ParticularTagStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (E : Expansion.{u} F V),
    let X := (E.S.input E.i).X
    ∀ (A : Framed X E.C) (N : A.frame.T.MatrixTwist X.L.n)
      (B : DualModel F A.chart.group X.base.galoisL) (M : ParticularDual.Maximal X)
      (P : ∀ w, WeylPosition X N w),
      B.embed A.frame.T.choice = N.j → N.lift = X.dualTwist → M.Rigid → Parent M P →
      (∀ w z, Agree A.frame.T ((P w).move z) (pull (P w) z)) ∧
      ∀ (j : E.family.J) (a : Position E N j), Child A P a →
        let f := E.P.norm E.i j
        (∀ u, Agree A.frame.T (pull (P (read A (f.weyl u))) a.s) a.s) ∧
        ∀ v : X.base.W,
          let σ := X.base.projection v
          Agree A.frame.T (pull (P (read A (f.shift σ))) (galois A.frame.T σ a.s)) a.s

end Langlands.Stabilization.Descent
