import Langlands.Endoscopy.Weighted.FacetGeometricFixedPoints
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.IntegralModel.LieLattice

/-! # Integral models of a chart at the origin and reduction at a tame point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme IsLocalRing
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Residue

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "K" => SeparableClosure F

/-- The residue map of the integers of the separable closure, in the residue
coordinates of a tame frame. -/
def TameFrame.integerResidue (B : TameFrame A) :
    sepClosureIntegers F →+* AlgebraicClosure k :=
  B.extensionIntegersResidue.toRingHom.comp (IsLocalRing.residue (sepClosureIntegers F))

/-- An element of the separable closure is integral with the given residue. -/
def TameFrame.ReducesTo (B : TameFrame A) (c : K) (z : AlgebraicClosure k) : Prop :=
  ∃ h : c ∈ sepClosureIntegers F, B.integerResidue ⟨c, h⟩ = z

/-- Chart coordinates are integral, with the given residues. -/
def TameFrame.ReducesCoords (B : TameFrame A) {D : BasedDatum.{i,x,y}} {R : Set D.I}
    (c : ToralPoint D K × (R → K)) (z : Facet.Residues R k) : Prop :=
  (∀ χ, B.ReducesTo (c.1 χ) (z.1 χ)) ∧ ∀ a, B.ReducesTo (c.2 a) (z.2 a)

end Residue

namespace Facet

section Points

variable {F : Type u} [Field F]

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- A rational point as a point with coefficients in the separable closure. -/
def geometricPoint (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints G →* GeometricLie.Points K G :=
  (Lie.affineMap G (Algebra.ofId F K)).comp (AffineWeil.sectionsCoeffEquiv F G).toMonoidHom

/-- Points with coefficients in the separable closure as sections of the base
change. -/
def sectionsEquiv (G : GroupScheme (Spec (CommRingCat.of F))) :
    GeometricLie.Points K G ≃* rationalPoints (extG G) :=
  (Lie.affineBaseChangeEquiv F K G K).symm.trans (AffineWeil.sectionsCoeffEquiv K (extG G)).symm

end Points

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance originAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- An integral model of a chart at the origin of its apartment, reducing onto a
split chart: a smooth affine model of the base change of `C.G` over the integers
of the separable closure, whose Lie lattice consists of the vectors with integral
chart coordinates and whose integral sections are the sections with integral
character values preserving that lattice, together with an identification of
the points of its special fibre with the geometric points of the split group.
Under this identification
integral torus points reduce to the torus points with the reduced character
values, and the adjoint action of an integral section on vectors with integral
coordinates reduces to the adjoint action of its reduction on the split
coordinates of the reduced coordinates. -/
structure Chart.OriginModel (C : Chart R P) (S : SplitChart R k) where
  /-- The integral model. -/
  model : IntegralModel (sepClosureIntegers F) K (extG C.G)
  /-- The model is smooth. -/
  smooth : model.IsSmooth
  /-- The points of the special fibre as geometric points of the split group. -/
  special : rationalPoints model.specialFibre ≃* GeometricLie.Points (AlgebraicClosure k) S.G
  /-- The Lie lattice is the lattice of integral chart coordinates. -/
  lattice (X : Additive (lieKernel C.G K)) :
    (Lie.kernelBaseChangeLinearEquiv F K C.G K).symm X ∈ model.lieLattice ↔ C.splitBound 0 0 X
  /-- The integral sections are the sections with integral character values whose
  adjoint action preserves the lattice of integral chart coordinates. -/
  mem_integralPoints (s : rationalPoints (extG C.G)) :
    s ∈ model.integralPoints ↔
      (∀ χ : rationalCharacters (extG C.G),
        ((rationalCharacterEval χ s : Kˣ) : K) ∈ sepClosureIntegers F) ∧
      ∀ X, C.splitBound 0 0 (adjoint C.G K ((sectionsEquiv C.G).symm s) X) ↔
        C.splitBound 0 0 X
  /-- Integral torus points are integral and reduce to torus points. -/
  torus (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    (∀ χ, (Lie.characterValue (C.L.weight χ) h : K) ∈ sepClosureIntegers F) →
    ∃ (s : model.integralSections)
      (h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k)),
      model.integralPointMap s = sectionsEquiv C.G (C.point h) ∧
      (∀ χ, B.ReducesTo (Lie.characterValue (C.L.weight χ) h : K)
        (Lie.characterValue (S.L.weight χ) h' : AlgebraicClosure k)) ∧
      special (model.reduction s) = S.point h'
  /-- The adjoint action on integral coordinates reduces to the split adjoint action. -/
  adjoint (s : model.integralSections) (X : Additive (lieKernel C.G K)) (z z' : Residues R k) :
    B.ReducesCoords (C.expand.symm X) z →
    B.ReducesCoords (C.expand.symm
      (adjoint C.G K ((sectionsEquiv C.G).symm (model.integralPointMap s)) X)) z' →
    S.expand z' = adjoint S.G (AlgebraicClosure k) (special (model.reduction s)) (S.expand z)

/-- A torus point of the chart whose value on every root `a` is the chosen power
of the uniformizer of valuation `v a`. -/
def Chart.Shift (C : Chart R P) (v : ToralPoint D ℚ)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : Prop :=
  ∀ a : R, ∃ hr : ¬ ringChar k ∣ (v (D.datum.root a)).den,
    (Lie.characterValue (C.L.weight (D.datum.root a)) h : K) = B.power _ hr

namespace Chart.OriginModel

variable {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S)

/-- Reduction of integral sections to geometric points of the split group. -/
def reduce : M.model.integralSections →* GeometricLie.Points (AlgebraicClosure k) S.G :=
  M.special.toMonoidHom.comp M.model.reduction

/-- Conjugation of rational points by a geometric point, as sections of the base
change. -/
def conjugate (g : GeometricLie.Points K C.G) : rationalPoints C.G →* rationalPoints (extG C.G) :=
  (sectionsEquiv C.G).toMonoidHom.comp ((MulAut.conj g).toMonoidHom.comp (geometricPoint C.G))

/-- The rational points whose conjugate by the torus point `C.point h` is
integral for the model. -/
def integral (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    Subgroup (rationalPoints C.G) :=
  M.model.integralPoints.comap (conjugate (C.point h))

/-- The reduction at the point shifted by `h`: conjugate by `C.point h` and
reduce the resulting integral section. -/
def pointReduction (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    M.integral h →* GeometricLie.Points (AlgebraicClosure k) S.G :=
  M.reduce.comp ((MonoidHom.ofInjective M.model.integralPointMap_injective).symm.toMonoidHom.comp
    ((conjugate (C.point h)).subgroupComap M.model.integralPoints))

/-- The reduction at the point shifted by `h`, restricted to the full fixer of
`v` when every point of the fixer becomes integral after conjugation. -/
def fixerReduction {v : ToralPoint D ℚ} (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (hle : C.fixer v ≤ M.integral h) :
    C.fixer v →* GeometricLie.Points (AlgebraicClosure k) S.G :=
  (M.pointReduction h).comp (Subgroup.inclusion hle)

end Chart.OriginModel

end Facet

end Langlands.Endoscopy.Weighted
