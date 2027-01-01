import Langlands.Stabilization.Descent.DescentComparison
import Langlands.Stabilization.TwistedElliptic.MatrixTwist

/-! # The pinned position and its ordinary projection in MW VII.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Descent

open Global StableParameters DescentRefinement Elliptic TwistedElliptic
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open scoped Classical

universe u v w r

namespace ParticularProjection

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {L : QuasiSplitChart F} {T : EndoscopicTorus L}

/-- A matrix carrying the family representative to torus position. -/
structure Position (E : Expansion.{u} F V) (M : T.MatrixTwist (E.S.input E.i).X.L.n)
    (j : E.family.J) where
  x : ComplexGL (E.S.input E.i).X.L.n
  s : TorusDualPoints T.choice
  mem : x ∈ (E.S.input E.i).X.L.dual
  conjugates : x * (E.family.datum j).datum.s * x⁻¹ = M.j s * M.lift

variable {E : Expansion.{u} F V} {M : T.MatrixTwist (E.S.input E.i).X.L.n} {j : E.family.J}

/-- Install the chosen position at the base point for the forgetful index.
All other torus coordinates are retained. -/
def Position.mark (a : Position E M j) (K : E.Torus) (b : E.Index → K.T)
    (rest : K.T → TorusDualPoints T.choice) : K.T → TorusDualPoints T.choice :=
  Function.update rest (b (.inl j)) a.s

variable {K : E.Torus} {p : Pair E.C}

/-- Coordinates for the ordinary endoscopic indices at one parameter.
The adjoint torus map is recorded in the ambient faithful matrix model. -/
structure Labels (C : DescentComparison.Data.{u,v,w,r} K p) (T : EndoscopicTorus L) where
  D : MatrixLGroup (E.S.input E.i).X.base.W
  label : C.Y.H → StandardEndoscopicDatum D
  faithful : ∀ h k, (label h).s = (label k).s → (label h).group = (label k).group → h = k
  quotient : TorusDualPoints T.choice →* ComplexGL D.n
  invariant : ∀ a, quotient (T.dualTwist a) = quotient a

/-- The torus formula for the actual projection at every triple. -/
def Labels.Reads {C : DescentComparison.Data.{u,v,w,r} K p} (A : Labels C T)
    (tag : K.T → TorusDualPoints T.choice) : Prop :=
  ∀ z : K.Triple p, (A.label (C.π z)).s = A.quotient (tag z.1)

end ParticularProjection

open ParticularProjection

/-- Put the distinguished family representative in pinned position at a
prescribed base point. Identify its projected index, also allowing torus
conjugation of that position. -/
def ParticularProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (K : E.Torus) {L : QuasiSplitChart F} {T : EndoscopicTorus L}
    (M : T.MatrixTwist (E.S.input E.i).X.L.n) (D₀ : (E.S.input E.i).X.Datum)
    (j : E.family.J) (x : ComplexGL (E.S.input E.i).X.L.n),
    center (E.S.input E.i).X.L.toMatrixLGroup = ⊥ → D₀.datum.s = M.lift →
    (E.family.datum j).IsEquivalence D₀ x →
    ∃ a : Position E M j, a.x = x ∧ a.s = 1 ∧
      ∀ b : E.Index → K.T, (∀ i, K.q (b i) = i) →
      K.q (b (.inl j)) = .inl j ∧
      (∀ rest, a.mark K b rest (b (.inl j)) = 1 ∧
        ∀ t, t ≠ b (.inl j) → a.mark K b rest t = rest t) ∧
      ∀ (p : Pair E.C) (C : DescentComparison.Data.{u,v,w,r} K p) (A : Labels C T)
        (tag : K.T → TorusDualPoints T.choice), A.Reads tag →
        (∃ y, tag (b (.inl j)) = y * a.s / T.dualTwist y) →
        ∀ z : K.Triple p, z.1 = b (.inl j) →
          (A.label (C.π z)).s = 1 ∧ (A.label (C.π z)).group = A.D.group ∧
          ∀ h₀ : C.Y.H, C.π z = h₀ ↔ (A.label h₀).s = 1

end Langlands.Stabilization.Descent
