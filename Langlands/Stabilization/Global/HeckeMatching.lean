import Langlands.Stabilization.Global.HeckeDecomposition
import Langlands.Stabilization.Global.HeckeTransfer

/-! # Transfer of spherical multipliers on adelic tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum

variable (F : Type) [Field F] [NumberField F]

/-- One group with its test space, unramified spectrum and stable orbital evaluations.
The latter are used on the connected quasisplit groups. -/
structure HeckeStage where
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine G.X.left]
  D : HeckeData F G
  U : HeckeSpectrum F G
  V : Finset (FinitePlace F)
  good : U.bad ⊆ V
  levels : D.CompatibleLevels U.K
  Regular : Type
  stable : D.space →ₗ[ℂ] (Regular → ℂ)

attribute [instance] HeckeStage.affine

variable {F}
namespace HeckeStage
variable (X : HeckeStage F)

abbrev Level (S : Finset (FinitePlace F)) := X.D.atLevel X.U.K S

/-- A function on tests factors through the stable orbital evaluations. -/
def Stable {B : Type*} (L : X.D.space → B) : Prop :=
  ∀ f g, X.stable f = X.stable g → L f = L g

/-- The analog of stability on one level. -/
def StableAt (S : Finset (FinitePlace F)) {B : Type*} (L : X.Level S → B) : Prop :=
  ∀ f g, X.stable (includeLevel f) = X.stable (includeLevel g) → L f = L g

/-- The stable orbital quotient carries the action of the spherical algebra. -/
def Spherical : Prop :=
  ∀ S, X.V ⊆ S → ∀ (h : X.U.SphericalTest S) (f g u w : X.Level S),
    X.stable (includeLevel f) = X.stable (includeLevel g) →
    u.val = convolve h f.val → w.val = convolve h g.val →
    X.stable (includeLevel u) = X.stable (includeLevel w)

/-- The stable analogues of (3.3.1)–(3.3.4), retaining both levels of indexing. -/
structure StableExpansion (L : X.D.space →ₗ[ℂ] ℂ) (P : X.U.LevelParts X.D)
    (A : X.U.ClassParts X.D) : Prop where
  level : ExpandsAt X.V L P
  global : Expands X.V L P A
  stableAt : ∀ S, X.V ⊆ S → X.StableAt S (P S)
  stable : X.Stable A

end HeckeStage

/-- The two realizations of transfer for a datum from `X` to `Y`.
Tests transfer from `X` to `Y`, classes in the opposite direction. -/
structure HeckeMatching (X Y : HeckeStage F) where
  T : HeckeTransfer Y.U Y.D X.U X.D
  orbital : X.D.space →ₗ[ℂ] (Y.Regular → ℂ)

namespace HeckeMatching
variable {X Y : HeckeStage F} (M : HeckeMatching X Y)

def Matches (f : X.D.space) (g : Y.D.space) : Prop := M.orbital f = Y.stable g

/-- Transfer at all places outside `S`, before passing to eventual equality. -/
def RelatedAt {S : Finset (FinitePlace F)} (b : Y.U.CAAt Y.D S) (a : X.U.CAAt X.D S) : Prop :=
  ∀ v (h : v ∉ S) (hv : v ∉ M.T.bad),
    (M.T.embedding v hv).Matches (b.val.value v h) (a.val.value v h)

/-- Unramified lifting with the prescribed character on the auxiliary centre. -/
def Lifts : Prop :=
  ∀ v (hv : v ∉ M.T.bad) b,
    (∀ z : Subgroup.center (PlaceGroupPoints F Y.G (.inr v)),
      ∀ w : Y.D.X, w.val = atOnePlace F Y.G v z.val → Y.U.eval v b z.val = (Y.D.χ w).val) →
    ∃ a, (M.T.embedding v hv).Matches b a

/-- The pullback of a basis multiplier acts by a finite sum of double cosets. -/
def Pulled {S : Finset (FinitePlace F)} (b : X.U.BasisTest S) (hv : b.v ∉ M.T.bad)
    (g w : Y.Level S) : Prop :=
  let p := M.T.pull b.v hv b.g
  ∃ reps : PlaceGroupPoints F Y.G (.inr b.v) → Finset (PlaceGroupPoints F Y.G (.inr b.v)),
    (∀ y ∈ p.support, IsDoubleCosetTransversal (Y.U.K b.v).toSubgroup y (reps y)) ∧
    w.val = p.sum (fun y c => c • fun t => ∑ x ∈ reps y, g.val ((atOnePlace F Y.G b.v x)⁻¹ * t))

/-- Transfer at the specified level, uniformity on Hecke types, and the
spherical fundamental lemma for one double coset at a time. -/
structure AtLevel (S : Finset (FinitePlace F)) : Prop where
  source : Y.V ⊆ S
  unramified : M.T.bad ⊆ S
  transfer : ∀ b : X.D.Bound, ∃ b' : Y.D.Bound, ∀ f : X.Level S, X.D.HasBound b f.val →
    ∃ g : Y.Level S, Y.D.HasBound b' g.val ∧ M.Matches (includeLevel f) (includeLevel g)
  fundamental : ∀ (b : X.U.BasisTest S) (f u : X.Level S) (g : Y.Level S),
    M.Matches (includeLevel f) (includeLevel g) → u.val = b.apply f.val →
    ∃ w : Y.Level S, M.Pulled b (fun h => b.outside (unramified h)) g w ∧
      M.Matches (includeLevel u) (includeLevel w)

/-- Inner sum of (3.3.7), at the unramified level. -/
def levelTerm {S : Finset (FinitePlace F)} (z : ↥(Y.U.CAAt Y.D S) →₀ ℂ)
    (a : X.U.CAAt X.D S) : ℂ :=
  z.sum (fun b c => if M.RelatedAt b a then c else 0)

/-- Group the coefficients by the pullback of any equivalence on target
classes, as in (3.3.8)–(3.3.9). -/
def classTerm {Q : Type*} (q : ↥(X.U.CA X.D) → Q) (z : ↥(Y.U.CA Y.D) →₀ ℂ) : Q →₀ ℂ :=
  Finsupp.mapDomain (q ∘ M.T.transfer.val) z

end HeckeMatching
end Langlands.Stabilization.Global
