import Langlands.Stabilization.TwistedElliptic.StableConjugacy
import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Correspondence of semisimple stable classes in MW VI.5.1 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.StableCorrespondence

open Global GroupScheme Endoscopy.SimultaneousTransfer TwistedElliptic

universe u

/-- A twisted space in coordinates at a rational origin. -/
structure Space (k : Type u) [Field k] where
  group : GroupScheme (Spec (CommRingCat.of k))
  reductive : IsConnectedReductive group
  twist : group ≅ group

namespace Space

variable {k : Type u} [Field k] (A : Space k)

abbrev Point := {p : rationalPoints A.group // TwistedSemisimple A.twist p}

variable [CharZero k]

/-- Stable conjugacy with the stable centralizer in the transporter condition. -/
def orbit (p : A.Point) : Set A.Point :=
  {q | StablyConjugate A.reductive A.twist p.val q.val}

abbrev Class := Set.range A.orbit

end Space

section Field

variable {k : Type u} [Field k] [CharZero k] (A B : Space k)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure k)

local instance affine (C : Space k) : IsAffineHom C.group.X.hom :=
  C.reductive.isAffineHom

/-- Pinning and geometric torus quotient for a fixed endoscopic correspondence. -/
structure Data where
  chart : NormChart ((bc).mapIso A.twist) ((bc).mapIso B.twist)
  weyl : chart.WeylCompatibility

abbrev Bar (C : Space k) := rationalPoints ((bc).obj C.group)

/-- Galois action on points of the base change. -/
def conjugate (σ : Gal k) : MulAut (Bar A) :=
  GaloisPointComparison.rationalConjugate k (AlgebraicClosure k) A.group σ

variable {A B}

/-- Graph in the two transported maximal tori, in the convention `g⁻¹ t g`. -/
def graph (D : Data A B) (g : Bar A) (h : Bar B) : Set (Bar A × Bar B) :=
  Set.range fun t => (g⁻¹ * D.chart.sourceT t * g,
    h⁻¹ * D.chart.targetT (D.chart.ξPoints t) * h)

/-- The graph is defined over `k`, including both tori since the torus map is onto. -/
def Descends (D : Data A B) (g : Bar A) (h : Bar B) : Prop :=
  ∀ σ : Gal k, Set.MapsTo (Prod.map (conjugate A σ) (conjugate B σ))
    (graph D g h) (graph D g h)

/-- The two rational points admit a diagram in the supplied pinning coordinates. -/
def Correspond (D : Data A B) (p : A.Point) (q : B.Point) : Prop :=
  ∃ t g h, Descends D g h ∧
    (rationalTwist ((bc).mapIso A.twist)).conj g (D.chart.sourceT t * D.chart.e) =
      baseChangeBasePoint (toAlgebraicClosure k) A.group p.val ∧
    (rationalTwist ((bc).mapIso B.twist)).conj h
      (D.chart.targetT (D.chart.ξPoints t) * D.chart.e') =
      baseChangeBasePoint (toAlgebraicClosure k) B.group q.val

/-- The endoscopic classes corresponding to `O` over one field. -/
def fibre (D : Data A B) (O : A.Class) : Set B.Class :=
  {P | ∃ p ∈ O.val, ∃ q ∈ P.val, Correspond D p q}

end Field

section Places

variable {F : Type u} [Field F] [NumberField F]

/-- Base change of both the group and the twisting automorphism. -/
def atCompletion (A : Space F) (v : Place F) : Space (Geometric.AtPlace F v) where
  group := (GroupScheme.baseChange (Spec.algebraMap F (Geometric.AtPlace F v))).obj A.group
  reductive := connectedReductiveFieldExtensionStatement F (Geometric.AtPlace F v)
    A.group A.reductive
  twist := (GroupScheme.baseChange (Spec.algebraMap F (Geometric.AtPlace F v))).mapIso A.twist

abbrev Classes (A : Space F) (V : Finset (Place F)) :=
  ∀ v : V, ↥(atCompletion A v).Class

abbrev Points (A : Space F) (V : Finset (Place F)) :=
  ∀ v : V, (atCompletion A v).Point

abbrev Charts (A B : Space F) (V : Finset (Place F)) :=
  ∀ v : V, Data (atCompletion A v) (atCompletion B v)

variable {A B : Space F} {V : Finset (Place F)}

def members (O : Classes A V) : Set (Points A V) :=
  {p | ∀ v, p v ∈ (O v).val}

/-- Index set of the endoscopic stable classes over the product of completions. -/
def endoscopicClasses (D : Charts A B V) (O : Classes A V) : Set (Classes B V) :=
  {P | ∀ v, P v ∈ fibre (D v) (O v)}

/-- The union `𝒪_{G̃'}` in VI.5.1, allowing the empty set. -/
def endoscopicUnion (D : Charts A B V) (O : Classes A V) : Set (Points B V) :=
  ⋃ P ∈ endoscopicClasses D O, members P

end Places

end Langlands.Stabilization.Descent.StableCorrespondence
