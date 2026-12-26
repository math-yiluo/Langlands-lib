import Langlands.Stabilization.Descent.ParameterPlaces

/-! # The stable distribution of MW VII.3.2 at a connected centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme StableCorrespondence TwistedElliptic
open Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Character coordinates for the dual centre used in the Tamagawa factor. -/
abbrev Triplet.DualCentre (X : Triplet F) :=
  Coefficient.CentreModel X.base.projection.toMonoidHom X.base.L.group
    (Endoscopy.Data.center X.base.L)

namespace Input

variable {A : Input F V} (e : A.Point)

abbrev fullGroup := (Centralizer.full A.X.group.reductive A.X.twist e.val).group
local instance fullGroupSmooth : Smooth (fullGroup (A := A) e).X.hom :=
  Centralizer.fullSmooth A.X.group.reductive A.X.twist e.val
local instance fullGroupAffine : IsAffineHom (fullGroup (A := A) e).X.hom :=
  Centralizer.fullAffine A.X.group.reductive A.X.twist e.val

abbrev connectedGroup := identityComponent (fullGroup (A := A) e)

/-- Geometric components fixed over the number field. -/
abbrev FixedXi :=
  let Z := fullGroup (A := A) e
  let H := ((identityComponent Z).affinePointsTarget (identityComponentι Z)
    (CommAlgCat.of F (AlgebraicClosure F))).range
  {c : Geom Z ⧸ H // ∀ x : Geom Z, QuotientGroup.mk x = c →
    ∀ σ : TwistedElliptic.Gal F, QuotientGroup.mk (σ • x) = c}

/-- A realization of the connected centralizer as an ordinary group. -/
structure CentralizerModel (A B : Input F V) (e : A.Point) where
  untwisted : B.X.twist = Iso.refl _
  trivial : B.X.a = 1
  identify : B.G ≅ connectedGroup (A := A) e
  ambient : A.X.DualCentre
  central : B.X.DualCentre
  finite : Finite (FixedXi (A := A) e)

namespace CentralizerModel

variable {A B : Input F V} {e : A.Point} (M : CentralizerModel A B e)

def inclusion : B.G ⟶ A.G :=
  M.identify.hom ≫ identityComponentι _ ≫
    (Centralizer.full A.X.group.reductive A.X.twist e.val).hom

/-- VII.1.2 (5) in the inner case, where the twist fixes the centre. -/
def Elliptic : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (a : T.toGrp ⟶ B.G),
    IsSplitComponent a ∧ IsSplitComponent (a ≫ M.inclusion)

/-- The global component factor and the two Tamagawa factors. -/
def factor : ℂ :=
  (Nat.card (FixedXi (A := A) e) : ℂ) * (M.ambient.tau : ℂ) * (M.central.tau : ℂ)⁻¹

/-- The regular indices for stable descent, in common centralizer measure
coordinates. The image index represents the point `x ε` at every place. -/
structure Rows where
  near : Filter B.stable.Index
  nonempty : near.NeBot
  insert : B.stable.Index → A.stable.Index
  source : B.stable.Index → Points B.X.space V
  target : A.stable.Index → Points A.X.space V
  tends : Tendsto (fun i => B.realization (source i)) near (𝓝 1)
  product : ∀ᶠ i in near, ∀ v : V,
    A.realization (target (insert i)) v =
      B.G.affinePointsTarget M.inclusion (placeCompletion F v.val) (B.realization (source i) v) *
        A.diagonal e v.val

variable {M}

/-- A representative of the local stable descent on the stable test quotient. -/
def Rows.Descends (r : M.Rows) (L : A.stable.Q →ₗ[ℂ] B.stable.Q) : Prop :=
  ∀ f, ∀ᶠ i in r.near, B.stable.eval i (L f) = A.stable.eval (r.insert i) f

end CentralizerModel

end Input

namespace System.Parameters

variable {S : System.{u} F V} (P : S.Parameters)

/-- For each quasi-split inner occurrence and parameter, choose a rational
representative with quasi-split connected centralizer and its descent. -/
structure CentralizerData (i : S.Inner) (x : (P.data i.val).Param) where
  epsilon : (S.input i.val).Point
  parameter : (P.data i.val).chi ⟨_, Set.mem_range_self epsilon⟩ = x
  system : System.{u} F V
  params : system.Parameters
  index : system.Inner
  identity : (system.input index.val).Point
  one : identity.val = 1
  model : Input.CentralizerModel (S.input i.val) (system.input index.val) epsilon
  rows : model.Rows
  descent : (S.input i.val).stable.Q →ₗ[ℂ] (system.input index.val).stable.Q
  matching : rows.Descends descent

namespace CentralizerData

variable {P} {i : S.Inner} {x : (P.data i.val).Param} (D : P.CentralizerData i x)

abbrev group := D.system.input D.index.val

def unipotent : Dist D.group.ordinary :=
  D.params.SA D.index ((D.params.data D.index.val).chi ⟨_, Set.mem_range_self D.identity⟩)

def stableUnipotent : Dist D.group.stable := D.group.lift.val.dualMap D.unipotent

/-- Evaluation after descent, with the ordinary-to-stable projection first. -/
def evaluate (L : (S.input i.val).stable.Q →ₗ[ℂ] D.group.stable.Q) : Dist (S.input i.val).ordinary :=
  D.model.factor • D.stableUnipotent.comp (L.comp (S.input i.val).stable.classOf)

/-- Auxiliary distribution of VII.3.2, extended by zero outside the domain
of the level and ellipticity conditions. -/
def auxiliary (R : (P.data i.val).Outside) : Dist (S.input i.val).ordinary :=
  if D.model.Elliptic ∧ R.GoodLevel x then D.evaluate D.descent else 0

end CentralizerData

/-- Stability, the vanishing cases and independence of the representative
of the descent germ for a distribution supported at the identity. -/
def CentralizerDescentStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (i : S.Inner) (x : (P.data i.val).Param) (D : P.CentralizerData i x)
    (R : (P.data i.val).Outside),
    (S.input i.val).IsStable (D.auxiliary R) ∧
    ((¬ D.model.Elliptic ∨ ¬ R.GoodLevel x) → D.auxiliary R = 0) ∧
    (D.stableUnipotent ∈ geometricAt D.group.stable D.rows.near →
      ∀ L, D.rows.Descends L → D.evaluate L = D.evaluate D.descent)

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
