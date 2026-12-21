import Langlands.Endoscopy.Weighted.FacetChart
import Langlands.Endoscopy.Weighted.RootLeading

/-! # Initial pinned coordinates and matching normalizer corrections -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

attribute [local instance] affineBaseChange rootsFinite

/-- A pinned group, root coordinates, a conjugator and root maps with unit
scaling, before constructing a Lie expansion or a descent table. -/
structure PinnedData (R : Set D.I) (P : TameGrading B) where
  G : GroupScheme (Spec (CommRingCat.of F))
  [ag : IsAffineHom G.X.hom]
  [ag' : IsAffine G.X.left]
  [fg : LocallyOfFiniteType G.X.hom]
  [sg : Smooth G.X.hom]
  redG : IsConnectedReductive G
  p : GaloisPinningData F K G
  L : LeviCoordinates p.toSplitPinning D R
  g : GeometricLie.Points K G
  m : KostantRootMaps p.toSplitPinning (fun _ => 1)

attribute [instance] PinnedData.ag PinnedData.ag' PinnedData.fg PinnedData.sg

namespace PinnedData

variable (C : PinnedData R P) (w : Words R)

/-- The root vectors specified by common words, before conjugation. -/
def vector (b : w.base ≃ C.p.base.support) (a : R) : Additive (lieKernel (extG C.G) K) :=
  adjoint (extG C.G) K ((w.word a).map (fun j => C.m.simpleLift (b j))).prod
    (C.p.pinning.rootVector (b (w.start a)))

/-- A decomposition with the prescribed simple lifts and differential of
    the torus inclusion. -/
structure Expansion where
  b : w.base ≃ C.p.base.support
  index (j : w.base) : C.L.index (b j).val = j.val
  nonzero (a : R) : C.vector w b a ≠ 0
  mem (a : R) : C.vector w b a ∈ weightSpace C.p.toSplitPinning.inclusion
    (C.L.weight (D.datum.root a))
  expand : (ToralPoint D K × (R → K)) ≃ₗ[K] Additive (lieKernel C.G K)
  toral (X : ToralPoint D K) : ∃ ξ : lieKernel C.p.toSplitPinning.torus.toGrp K,
    IsToralTangent ξ (C.L.coordinates X) ∧ expand (X, 0) = adjoint C.G K C.g
      (Lie.kernelBaseChangeLinearEquiv F K C.G K (toralVector C.p.toSplitPinning ξ))
  roots (z : R → K) : expand (0, z) = ∑ a : R, z a • adjoint C.G K C.g
    (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.vector w b a))

/-- The action on weights for any factorization of a normalizer correction. -/
def WeightFormula (t : Transport R k) : Prop :=
  ∀ (τ : TameOperator k) (σ : Gal(K/F)), τ.RealizedBy B σ →
    ∀ (z : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (a : List C.p.base.support),
      (Lie.affineBaseChangeEquiv F K C.G K).symm (C.g⁻¹ * (σ • C.g)) =
        (z ≫ C.p.toSplitPinning.inclusion.hom.hom) * (a.map C.m.simpleLift).prod →
      ∀ χ : D.X, C.L.weight (t.weight τ χ) = simpleWord C.p.toSplitPinning a •
        (C.p.galoisAction σ).weightEquiv (C.L.weight χ)

variable {C w}

/-- Retain the actual group, pinning and conjugator. -/
def Expansion.chart (e : C.Expansion w) : Chart R P where
  G := C.G
  redG := C.redG
  p := C.p
  L := C.L
  g := C.g
  raw := C.vector w e.b
  nonzero := e.nonzero
  mem := e.mem
  expand := e.expand
  toral := e.toral
  roots := e.roots

theorem Expansion.fromWords (e : C.Expansion w) : e.chart.FromWords w :=
  ⟨e.b, C.m, e.index, fun _ => rfl⟩

variable {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {Q : TameGrading B'} (C : PinnedData R P) (E : PinnedData R Q)

local notation "K'" => SeparableClosure F'

/-- Matching of the two normalizer corrections by a common simple word
and matching graded terms for every character of the torus factors. -/
def PairedProducts (b : C.p.base.support ≃ E.p.base.support) : Prop :=
  (∀ σ ∈ B.tameField.fixingSubgroup, σ • C.g = C.g) ∧
  (∀ σ' ∈ B'.tameField.fixingSubgroup, σ' • E.g = E.g) ∧
  ∀ (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/F')),
    τ.RealizedBy B σ → τ.RealizedBy B' σ' →
    ∃ (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
        (t' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K') (a : List C.p.base.support),
      (Lie.affineBaseChangeEquiv F K C.G K).symm (C.g⁻¹ * (σ • C.g)) =
        (t ≫ C.p.toSplitPinning.inclusion.hom.hom) * (a.map C.m.simpleLift).prod ∧
      (Lie.affineBaseChangeEquiv F' K' E.G K').symm (E.g⁻¹ * (σ' • E.g)) =
        (t' ≫ E.p.toSplitPinning.inclusion.hom.hom) * ((a.map b).map E.m.simpleLift).prod ∧
      ∀ χ : D.X, ∃ (x : B.tameField) (y : B'.tameField),
        (Lie.characterValue (C.L.weight χ) t).val = x.val ∧
        (Lie.characterValue (E.L.weight χ) t').val = y.val ∧
        SameGradedTerm P.graded Q.graded x y

/-- Initial compatibility, before passing to subgroups. -/
structure Matched (b : C.p.base.support ≃ E.p.base.support) : Prop where
  index (a : C.p.base.support) : C.L.index a.val = E.L.index (b a).val
  pinned (σ : Gal(K/F)) : KostantGalois.PreservesPinning σ C.p
  pinned' (σ' : Gal(K'/F')) : KostantGalois.PreservesPinning σ' E.p
  action (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/F')) :
    τ.RealizedBy B σ → τ.RealizedBy B' σ' → ∀ χ : D.X,
      C.L.weight.symm ((C.p.galoisAction σ).weightEquiv (C.L.weight χ)) =
        E.L.weight.symm ((E.p.galoisAction σ').weightEquiv (E.L.weight χ))
  products : C.PairedProducts E b

end PinnedData
end Langlands.Endoscopy.Weighted.Facet
