import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.Endoscopy.Weighted.RegularChartComparison
import Langlands.Endoscopy.Weighted.TameCentralizers

/-! # Descent in split coordinates for a Lie facet -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- The common character action, permutation of roots, valuations of the
root multipliers and their initial coefficients. -/
structure Transport (R : Set D.I) (k : Type r) [Field k] where
  weight : TameOperator k → D.X ≃ₗ[ℤ] D.X
  index : TameOperator k → R ≃ R
  root (τ : TameOperator k) (a : R) :
    weight τ (D.datum.root a) = D.datum.root (index τ a)
  shift : TameOperator k → R → ℚ
  residue : TameOperator k → R → (AlgebraicClosure k)ˣ

/-- Fixed apartment equations on the roots. A displacement in a central
cocharacter direction has no effect on the Lie filtration. -/
def Transport.Position (t : Transport R k) (v : ToralPoint D ℚ) : Prop :=
  ∀ (τ : TameOperator k) (a : R),
    v (D.datum.root (t.index τ a)) + t.shift τ a = v (D.datum.root a)

/-- The least valuation allowed in the root coordinate at depth `d`. -/
def rootDepth (v : ToralPoint D ℚ) (d : ℚ) (a : R) : ℚ := d - v (D.datum.root a)

/-- Common choices for producing root vectors from simple vectors. -/
structure Words (R : Set D.I) where
  base : Set R
  start : R → base
  word : R → List base

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance affineBaseChange {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance rootsFinite : Fintype R := Fintype.ofFinite R

/-- Split coordinates for a reductive group over `F`. The conjugator carries
vectors from the pinned chart to the chosen geometric torus. The full
character lattice is retained for every root subsystem. -/
structure Chart (R : Set D.I) (P : TameGrading B) where
  G : GroupScheme (Spec (CommRingCat.of F))
  [ag : IsAffineHom G.X.hom]
  [ag' : IsAffine G.X.left]
  [fg : LocallyOfFiniteType G.X.hom]
  [sg : Smooth G.X.hom]
  redG : IsConnectedReductive G
  p : GaloisPinningData F K G
  L : LeviCoordinates p.toSplitPinning D R
  g : GeometricLie.Points K G
  raw : R → Additive (lieKernel (extG G) K)
  nonzero (a : R) : raw a ≠ 0
  mem (a : R) : raw a ∈ weightSpace p.toSplitPinning.inclusion (L.weight (D.datum.root a))
  expand : (ToralPoint D K × (R → K)) ≃ₗ[K] Additive (lieKernel G K)
  toral (X : ToralPoint D K) : ∃ ξ : lieKernel p.toSplitPinning.torus.toGrp K,
    IsToralTangent ξ (L.coordinates X) ∧ expand (X, 0) =
      adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector p.toSplitPinning ξ))
  roots (z : R → K) : expand (0, z) = ∑ a : R, z a •
    adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K (raw a))

attribute [instance] Chart.ag Chart.ag' Chart.fg Chart.sg

namespace Chart

variable (C : Chart R P)

/-- A root vector in the chosen geometric apartment. -/
def root (a : R) : Additive (lieKernel C.G K) :=
  adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.raw a))

/-- The embedded torus on geometric points. -/
def point (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : GeometricLie.Points K C.G :=
  C.g * Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) * C.g⁻¹

/-- The pinning and the choices of words produce precisely these root vectors. -/
def FromWords (w : Words R) : Prop :=
  ∃ (b : w.base ≃ C.p.base.support) (m : KostantRootMaps C.p.toSplitPinning (fun _ => 1)),
    (∀ a, C.L.index (b a).val = a.val) ∧ ∀ a : R, C.raw a =
      adjoint (extG C.G) K ((w.word a).map (fun j => m.simpleLift (b j))).prod
        (C.p.pinning.rootVector (b (w.start a)))

/-- Absolute Galois descent on the torus, its tangent and the root lines.
The scalar on each line is measured in the framed tame field. -/
structure Realizes (t : Transport R k) : Prop where
  torus (τ : TameOperator k) (σ : Gal(K/F)) : τ.RealizedBy B σ →
    ∀ h, ∃ h', σ • C.point h = C.point h' ∧ ∀ χ : D.X,
      σ (Lie.characterValue (C.L.weight χ) h : K) =
        (Lie.characterValue (C.L.weight (t.weight τ χ)) h' : K)
  tangent (τ : TameOperator k) (σ : Gal(K/F)) : τ.RealizedBy B σ →
    ∀ X, σ • C.expand (X, 0) = C.expand (changePoint (t.weight τ) (galoisValues σ) X, 0)
  multiplier (τ : TameOperator k) (σ : Gal(K/F)) : τ.RealizedBy B σ →
    ∀ a : R, ∃ c : P.graded.piece (t.shift τ a),
      P.graded.reduce _ c = (t.residue τ a : AlgebraicClosure k) ∧
      σ • C.root a = c.val.val • C.root (t.index τ a)
  tame (σ : Gal(K/F)) : (∀ z : B.tameField, σ z.val = z.val) → ∀ a : R, σ • C.root a = C.root a

end Chart
end Langlands.Endoscopy.Weighted.Facet
