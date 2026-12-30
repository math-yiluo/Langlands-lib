import Langlands.Ngo.OrdinaryWeightedCount
import Langlands.Ngo.Counting.CompletedNeutralIndex
import Langlands.Ngo.Counting.RootLineCount

/-! # Ordinary comparison on the transverse locus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting _root_.Representation
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})
local notation "L" => CompletedField P.F
local notation "Y" => torusAction P.F (SeparableClosure P.F) P.J.group

/-- Ambient discriminant valuation at the geometric point of the disc. -/
def ambientOrder : ℕ :=
  (P.A.discDiscriminant (P.geometricParameter ≫ P.ν)).order.toNat

/-- Discriminant valuation before transfer. -/
def endoscopicOrder : ℕ :=
  (P.B.discDiscriminant P.geometricParameter).order.toNat

/-- Simple transitivity for the full ambient integral model at small order. -/
def SmallAmbientTorsor : Prop :=
  P.ambientOrder ≤ 1 →
  ∀ M M', P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M →
    P.ambient.IsSectionModel (P.section₀ ≫ P.ν) P.generic_transfer M' →
    ∀ (ρ : L ≃ₐ[P.F] L) hρ (A : CosetFibre P.s M L ρ hρ) (U : A.FullFibre M'),
      letI := U.action
      ∀ x y : LieCosets P.s L, ∃! p : PicardPoints M' L, p • x = y

/-- Simple transitivity for the full endoscopic integral model at small order. -/
def SmallEndoscopicTorsor : Prop :=
  P.endoscopicOrder ≤ 1 →
  ∀ N N', P.endoscopic.IsNeutralModel P.section₀ P.generic N →
    P.endoscopic.IsSectionModel P.section₀ P.generic N' →
    ∀ (ρ : L ≃ₐ[P.F] L) hρ (B : CosetFibre P.t N L ρ hρ) (V : B.FullFibre N'),
      letI := V.action
      ∀ x y : LieCosets P.t L, ∃! p : PicardPoints N' L, p • x = y

/-- Equality on the completed disc in the first two cases of Lemma 8.5.7. -/
def SmallNeutralEquality : Prop :=
  P.endoscopicOrder ≤ 1 → P.exponent = 0 →
  ∀ M N, P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M →
    P.endoscopic.IsNeutralModel P.section₀ P.generic N →
    ∀ f : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K f.hom →
      (M.baseChangeValued L).integralPoints = completedTransport N f.hom

/-- A loop representing a given full Picard point has the class of a negative
complementary coroot in a transferred cocharacter chart. -/
def IsNegativeCoroot {M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp}
    {ρ : L ≃ₐ[P.F] L} {hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)}
    (A : CosetFibre P.s M L ρ hρ) (M' : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp)
    (x : PicardPoints M' L) : Prop :=
  ∃ (p : P.GeometricLift) (C : P.GeometricChart p) (j : P.D.I),
    P.d.κ (ofAdd (P.D.datum.coroot j)) ≠ 1 ∧
    ∃ g, picardClass M' L g = x ∧
      A.coordinates (GroupTheory.twistClass (picardAut M L ρ hρ) (picardClass M L g)) =
        ofAdd (Coinvariants.mk Y (C.cochar (-P.D.datum.coroot j)))

/-- Root subgroup coordinates and the neutral torus quotient have the same
Frobenius sign. The node shift in the nonsplit case is marked on the lattice. -/
def SimpleResultantChart : Prop :=
  P.endoscopicOrder = 0 → P.ambientOrder = 2 → P.exponent = 1 →
  ∀ M M' N, P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M →
    P.ambient.IsSectionModel (P.section₀ ≫ P.ν) P.generic_transfer M' →
    P.endoscopic.IsNeutralModel P.section₀ P.generic N →
    ∀ f : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K f.hom →
    ∀ Fr : Gal(SeparableClosure P.F/P.F),
      LocalGalois.SepClosed.absoluteResidueHom P.F (SeparableClosure P.F) Fr =
        Galois.FiniteField.geometricFrobenius 𝓀[P.F] →
      let ρ := completedFieldAut P.F (Fr.restrictNormal (inertiaFixedField P.F))
      ∀ hρ (A : CosetFibre P.s M L ρ hρ) (U : A.FullFibre M') (hM : M.IsSmooth)
        [GeometricallyConnected M.group.X.hom],
        A.HasKottwitzCoordinates P.J.torus.isTorus hM →
        letI := U.action
        ∃ (split : Bool) (B : Type y) (_ : CommGroup B) (c : PicardPoints M' L →* B)
          (a : B) (D : RootLineChart P.k c (picardAut M' L ρ hρ) A.frob split a),
          HasTorusQuotient P.k M N f.hom (picardAut M L ρ hρ) split ∧
          (split = false → P.IsNegativeCoroot A M' (D.lift a))

end OrdinaryPair

/-- The local ordinary fundamental lemma in the three transverse cases,
conditional on the indicated geometric descriptions of the two fibres,
the neutral models and the integral centre. -/
def OrdinaryTransverseStatement : Prop :=
  Local.GeometricArcCentreStatement.{u,u} →
  ∀ P : OrdinaryPair.{u,i,y}, P.endoscopicOrder + P.exponent ≤ 1 →
    P.SmallEndoscopicTorsor → P.SmallAmbientTorsor → P.SmallNeutralEquality →
    P.SimpleResultantChart → P.Comparison

end Langlands.Ngo
