import Langlands.Stabilization.Descent.CoveringTrace
import Langlands.Stabilization.Descent.CoveringEndoscopic
import Langlands.Stabilization.Descent.CoveringCharacterAverage
import Langlands.Stabilization.Descent.DescentIdentity

/-! # Stable unipotent recursion under a covering, MW VII.4.6 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients Endoscopy.Weighted.OrbitalGerm
open scoped Classical

universe u v

namespace CoveringStable

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- An identity parameter in the quasi-split inner recursion, together with τ′. -/
structure Node (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  E : DescentIdentity.Expansion.{u} F V
  inner : E.input.X.QuasiSplitInner
  t : ℝ

namespace Node

variable (X : Node F V)

abbrev input := X.E.input
abbrev J := X.E.family.J
abbrev child (j : X.J) := X.E.system.input (X.E.system.child X.E.i j).val
abbrev transfer (j : X.J) := (X.E.family.term j).transfer
abbrev weight (j : X.J) := Coefficient.mwCoefficient (X.E.family.term j).globalData

def level : CoveringUnipotent.Level F V :=
  ⟨X.input, X.E.params.data X.E.i, X.E.source.point, X.E.source.one⟩

def stable : Dist X.input.ordinary :=
  X.E.params.SA ⟨X.E.i, X.inner⟩ X.E.source.p.classOf

def onStable : Dist X.input.stable := X.input.lift.val.dualMap X.stable

def form (j : X.J) : Dist (X.child j).stable :=
  (X.child j).lift.val.dualMap
    (X.E.params.SA (X.E.system.child X.E.i j) (X.E.lower j).p.classOf)

end Node

/-- Vary the compacts away from V. The stable forms are unchanged in the
identified test spaces. Only the invariant term and the transfers may vary. -/
structure Change (Y : Node.{u} F V) where
  target : Node.{u} F V
  index : Y.J ≃ target.J
  top : Y.input.ordinary.Q ≃ₗ[ℂ] target.input.ordinary.Q
  lower : ∀ d, (Y.child d).stable.Q ≃ₗ[ℂ] (target.child (index d)).stable.Q
  weights : ∀ d, target.weight (index d) = Y.weight d
  stable : ∀ f, target.stable (top f) = Y.stable f
  forms : ∀ d f, target.form (index d) (lower d f) = Y.form d f

variable {Y : Node.{u} F V}

/-- Level-dependent transfer in the fixed test spaces of the original level. -/
def Change.transfer (C : Change Y) (d : Y.J) :=
  (C.lower d).symm.toLinearMap.comp ((C.target.transfer (C.index d)).comp C.top.toLinearMap)

structure Pair (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  X : Node.{u} F V
  Y : Node.{u} F V
  pull : X.input.ordinary.Q →ₗ[ℂ] Y.input.ordinary.Q

/-- A sufficiently large set of places as in the proof of VII.4.6(3).
The subgroups represent rational points, the places in V, the remaining
places of the set, and the outside compact, respectively. -/
structure Levels (P : Pair.{u} F V) where
  G : Type
  [group : Group G]
  R : Subgroup G
  B : Subgroup G
  H : Subgroup G
  K : Subgroup G
  fac : ∀ g : G, ∃ (a : R) (b : B) (h : H) (k : K), g = a.val * b.val * h.val * k.val
  N : Subgroup H
  [finite : Fintype (H ⧸ N)]
  r : H ⧸ N → H
  reps : ∀ x, (↑((r x)⁻¹) : H ⧸ N) = x
  A : Type
  [grp : Group A]
  [fin : Fintype A]
  enumerate : A ≃ H ⧸ N
  ω : P.Y.J → G →* ℂˣ
  rational : ∀ d, R ≤ (ω d).ker
  compact : ∀ d, K ≤ (ω d).ker
  trivial : ∀ d, N ≤ ((ω d).comp H.subtype).ker
  π : Representation ℂ B P.Y.input.ordinary.Q
  fixed : ∀ b f, π b (P.pull f) = P.pull f
  change : H → Change P.Y
  origin : ∀ d, (change 1).transfer d = P.Y.transfer d
  inside : ∀ d (b : B) h t, (change h).transfer d (π b t) =
    (ω d b.val : ℂ) • (change h).transfer d t
  outside : ∀ d (h : H) t, (change h).transfer d t =
    (ω d h.val : ℂ)⁻¹ • (change 1).transfer d t
  matchData : P.X.J ≃ {d : P.Y.J // ω d = 1}

namespace Levels

attribute [instance] group finite grp fin
variable {P : Pair F V} (L : Levels P)

def ordinary : CoveringUnipotent.Pair F V L.A where
  base := P.X.level
  sc a := (L.change (L.r (L.enumerate a))).target.level
  pull a := (L.change (L.r (L.enumerate a))).top.toLinearMap.comp P.pull
  t := P.X.t
  ts := P.Y.t

/-- The geometric and analytic inputs of VII.4.4 at the trivial character. -/
def Realized : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U)
    (Z : CoveringUnipotent.Expansion F V L.A U (fun _ => 1)) (i : Z.I),
    Z.D i = L.ordinary ∧ Z.Expands ∧ CoveringTrace.Analytic Z (fun _ => 1) ∧
      CoveringSplitting.OnGenerators Z

end Levels

/-- The two auxiliary central-character evaluations, the test-function square
of VII.4.5(3) and the input to the weight comparison of VII.4.5(4). -/
structure Auxiliary (P Q : Pair.{u} F V) (j : P.X.J) (d : P.Y.J) where
  dimension : Q.X.input.X.dimSC = (P.X.child j).X.dimSC
  aux : (P.X.child j).stable.Q →ₗ[ℂ] Q.X.input.ordinary.Q
  auxStar : (P.Y.child d).stable.Q →ₗ[ℂ] Q.Y.input.ordinary.Q
  eval : ∀ t, P.X.form j t = Q.X.stable (aux t)
  evalStar : ∀ t, P.Y.form d t = Q.Y.stable (auxStar t)
  commutes : ∀ f, Q.pull (aux (P.X.transfer j f)) = auxStar (P.Y.transfer d (P.pull f))
  weights : CoveringEndoscopic.Matched.{0} F (P.X.weight j) (P.Y.weight d)
    P.X.t P.Y.t Q.X.t Q.Y.t

/-- A collection closed under the proper endoscopic comparisons. -/
structure Family (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  I : Type v
  pair : I → Pair.{u} F V
  levels : ∀ i, Levels (pair i)
  child : ∀ i, (pair i).X.J → I
  aux : ∀ i j, Auxiliary (pair i) (pair (child i j)) j ((levels i).matchData j).val

namespace Pair

variable (P : Pair F V)

def Compared : Prop :=
  (P.X.t : ℂ)⁻¹ • P.X.stable = (P.Y.t : ℂ)⁻¹ • P.pull.dualMap P.Y.stable

def OnStable : Prop :=
  P.Y.input.IsStable P.Y.stable →
  ∀ p : P.X.input.stable.Q →ₗ[ℂ] P.Y.input.stable.Q,
    (∀ f, P.Y.input.stable.classOf (P.pull f) = p (P.X.input.stable.classOf f)) →
    (P.X.t : ℂ)⁻¹ • P.X.onStable = (P.Y.t : ℂ)⁻¹ • p.dualMap P.Y.onStable

end Pair
end CoveringStable

open CoveringStable

/-- Stable unipotent comparison under the character, measure and transfer
hypotheses of VII.4.5–6 and the analytic hypotheses of VII.4.4. -/
def CoveringStableStatement : Prop :=
  DescentIdentityStatement.{u} → CoveringEndoscopicStatement.{0} →
  Coefficient.ArthurKottwitzCoefficientStatement.{0} →
  CoveringLeviRatioStatement → CoveringUnipotentStatement.{0,0,0} →
  CoveringSplittingStatement → CoveringTraceStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (T : CoveringStable.Family.{u,v} F V),
    (∀ i, (T.levels i).Realized) → ∀ i, (T.pair i).Compared ∧ (T.pair i).OnStable

end Langlands.Stabilization.Descent
