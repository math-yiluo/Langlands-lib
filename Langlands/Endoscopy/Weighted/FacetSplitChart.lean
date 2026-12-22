import Langlands.Endoscopy.Weighted.FacetNormalization

/-! # Split Lie coordinates for a reductive group over a finite field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance splitAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance splitRootsFinite : Fintype R := Fintype.ofFinite R

variable (R k) in
/-- Split coordinates for a reductive group over the field `k`: the torus of
the pinning is split over `k`, the root vectors are `k`-rational, and the
geometric Lie algebra over the algebraic closure is the torus tangent space
`ToralPoint D kbar` plus one line for every root. These are the data of a
`Chart` over a local field with the conjugator omitted. -/
structure SplitChart where
  G : GroupScheme (Spec (CommRingCat.of k))
  [ag : IsAffineHom G.X.hom]
  [ag' : IsAffine G.X.left]
  [fg : LocallyOfFiniteType G.X.hom]
  [sg : Smooth G.X.hom]
  redG : IsConnectedReductive G
  p : GaloisPinningData k (AlgebraicClosure k) G
  split (σ : Gal(AlgebraicClosure k/k)) : p.galoisAction σ = 1
  L : LeviCoordinates p.toSplitPinning D R
  raw : R → Additive (lieKernel (extG G) (AlgebraicClosure k))
  nonzero (a : R) : raw a ≠ 0
  mem (a : R) : raw a ∈ weightSpace p.toSplitPinning.inclusion (L.weight (D.datum.root a))
  expand : (ToralPoint D (AlgebraicClosure k) × (R → AlgebraicClosure k)) ≃ₗ[AlgebraicClosure k]
    Additive (lieKernel G (AlgebraicClosure k))
  toral (X : ToralPoint D (AlgebraicClosure k)) :
    ∃ ξ : lieKernel p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
      IsToralTangent ξ (L.coordinates X) ∧
        expand (X, 0) = Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) G
          (AlgebraicClosure k) (toralVector p.toSplitPinning ξ)
  roots (z : R → AlgebraicClosure k) : expand (0, z) = ∑ a : R, z a •
    Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) G (AlgebraicClosure k) (raw a)

attribute [instance] SplitChart.ag SplitChart.ag' SplitChart.fg SplitChart.sg

namespace SplitChart

variable (C : SplitChart R k)

/-- A root vector in the geometric Lie algebra. -/
def root (a : R) : Additive (lieKernel C.G kbar) :=
  Lie.kernelBaseChangeLinearEquiv k kbar C.G kbar (C.raw a)

/-- The embedded torus on geometric points. -/
def point (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp kbar) :
    GeometricLie.Points kbar C.G :=
  Lie.affineBaseChangeEquiv k kbar C.G kbar (h ≫ C.p.toSplitPinning.inclusion.hom.hom)

/-- The pinning and the choices of words produce precisely these root vectors. -/
def FromWords (w : Words R) : Prop :=
  ∃ (b : w.base ≃ C.p.base.support) (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)),
    (∀ a, C.L.index (b a).val = a.val) ∧ ∀ a : R, C.raw a =
      adjoint (extG C.G) kbar ((w.word a).map (fun j => m.simpleLift (b j))).prod
        (C.p.pinning.rootVector (b (w.start a)))

/-- The two split charts agree on torus points with every character value
preserved and on the surviving tangent coordinates. -/
structure Restricts (C : SplitChart R k) (E : SplitChart S k) (h : S ⊆ R) (j : E.G ⟶ C.G) :
    Prop where
  closed : IsClosedSubgroup j
  torus (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp kbar) :
    ∃ b : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp kbar, E.point b ≫ j.hom.hom = C.point a ∧
      ∀ χ : D.X, Lie.characterValue (E.L.weight χ) b = Lie.characterValue (C.L.weight χ) a
  expand (X : ToralPoint D kbar) (z : S → kbar) :
    Lie.targetMapLinear j kbar (E.expand (X, z)) = C.expand (X, insertRoots h z)

/-- Inherit a specified system of word vectors from an ambient split chart. -/
def NormalizedBy (C : SplitChart R k) (w : Words W) : Prop :=
  ∃ (M : SplitChart W k) (h : R ⊆ W) (j : C.G ⟶ M.G), M.FromWords w ∧ M.Restricts C h j

/-- The coordinates are defined over `k`: the arithmetic Galois group acts on
the geometric Lie algebra through its action on the coordinates. -/
structure Rational (C : SplitChart R k) : Prop where
  tangent (σ : Gal(kbar/k)) (X : ToralPoint D kbar) :
    σ • C.expand (X, 0) = C.expand (σ.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp X, 0)
  root (σ : Gal(kbar/k)) (a : R) : σ • C.root a = C.root a

end SplitChart
end Langlands.Endoscopy.Weighted.Facet
