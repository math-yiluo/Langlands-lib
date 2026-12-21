import Langlands.Endoscopy.Weighted.FacetChart
import Langlands.Endoscopy.Weighted.RootLeading

/-! # Matching the geometric transporters of two Levi charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  (C : Chart S P)

local notation "K" => SeparableClosure F
local notation "Gₛ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) C.G

local instance : IsAffineHom (Gₛ).X.hom := by
  change IsAffineHom (Limits.pullback.snd C.G.X.hom (algebraBaseMap F K))
  infer_instance

local instance : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

/-- Representative of a reflection via the two opposite root groups. The
specified scalar times the positive tangent is the chart root vector. -/
def IsRootLift (a : S) (c : Kˣ) (n : GeometricLie.Points K C.G) : Prop :=
  let p := C.p.toSplitPinning
  let j := C.L.index.symm a
  ∃ x y : Ga K ⟶ Gₛ,
    VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j) ∧
    VectorGroup.IsTorusEquivariant p.inclusion y (-p.rootDatum.root j) ∧
    (∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x y Z) ∧
    (c : K) • Lie.targetMapLinear x K (gaEpsilon K) = C.raw a ∧
    n = C.g * Lie.affineBaseChangeEquiv F K C.G K
      (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1) * C.g⁻¹

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
  {Q : TameGrading B'} (E : Chart S Q)

local notation "K'" => SeparableClosure L

/-- Geometric transporters from the chart tori to the tori of the elements.
For each tame operator, the two coboundaries have a common reflection word,
with matching graded scalars for the lifts and for every torus character. -/
def PairedTransporters (g : GeometricLie.Points K C.G) (g' : GeometricLie.Points K' E.G) : Prop :=
  (∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) ∧
  (∀ σ' ∈ B'.tameField.fixingSubgroup, σ' • g' = g') ∧
  ∀ (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/L)),
    τ.RealizedBy B σ → τ.RealizedBy B' σ' →
    ∃ (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
        (t' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K') (l : List S)
        (n : S → GeometricLie.Points K C.G) (n' : S → GeometricLie.Points K' E.G),
      g⁻¹ * (σ • g) = C.point t * (l.map n).prod ∧
      g'⁻¹ * (σ' • g') = E.point t' * (l.map n').prod ∧
      (∀ a ∈ l, ∃ (c : Kˣ) (c' : K'ˣ) (x : B.tameField) (y : B'.tameField),
        C.IsRootLift a c (n a) ∧ E.IsRootLift a c' (n' a) ∧
        c.val = x.val ∧ c'.val = y.val ∧ SameGradedTerm P.graded Q.graded x y) ∧
      ∀ χ : D.X, ∃ (x : B.tameField) (y : B'.tameField),
        (Lie.characterValue (C.L.weight χ) t).val = x.val ∧
        (Lie.characterValue (E.L.weight χ) t').val = y.val ∧
        SameGradedTerm P.graded Q.graded x y

end Langlands.Endoscopy.Weighted.Facet.Chart
