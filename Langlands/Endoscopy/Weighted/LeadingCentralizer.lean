import Langlands.Endoscopy.Weighted.LeadingLocalization
import Langlands.Endoscopy.Weighted.LeadingPositions
import Langlands.Endoscopy.Weighted.LeadingHeightMotion
import Langlands.Endoscopy.Weighted.FacetMaxTorus
import Langlands.Endoscopy.Weighted.FacetSpecial

/-! # Leading centralizers with compatible apartments and stabilizer measures -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}

namespace Inherited

local instance pointMeas {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] : MeasurableSpace (rationalPoints G) :=
  @borel _ (rationalPointTopology F G.X)

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ : ToralPoint D ℚ}

/-- Compatibility of the centralizer chart with a new conjugator in the original
Levi. The leading lift has the same central reduction at every position. -/
structure Centralized.Aligned (H : Centralized o u w₀) (l : T ⊆ R) (s : Transport R k)
    (g : GeometricLie.Points (SeparableClosure F) Y.M.G) : Prop where
  realizes : (Y.C.rechart (g ≫ Y.i.hom.hom)).Realizes s
  restricts : (Y.C.rechart (g ≫ Y.i.hom.hom)).Restricts H.H.C l H.j
  levi_apartment : Y.M.MaxApartment
  orbit : LeadingOrbit (Y.C.rechart (g ≫ Y.i.hom.hom)) H.H.C H.j
    (Lie.targetMapLinear Y.i F o.z) (Lie.targetMapLinear Y.i F (o.z + o.x)) d Z
  lift : ∃ z : RationalLie.Space H.H.C.G, Lie.targetMapLinear H.j F z = Lie.targetMapLinear Y.i F o.z ∧
    (∀ a : rationalPoints H.H.C.G, a • z = z) ∧
    ∀ w, ∃ h : z ∈ H.H.f.lattice w d, H.H.f.leading w d ⟨z, h⟩ = (Z, 0)
  stabilizers : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F (o.z + o.x)) =
    (stabilizer (rationalPoints H.H.C.G) (Lie.targetMapLinear H.H.i F H.y)).map
      (rationalPoints.map H.j)
  haar : o.measure.dt.map Subtype.val =
    H.measure.dt.map (fun a => rationalPoints.map H.j a.val)
  discriminant : lieDiscriminantFactor F (Lie.targetMapLinear Y.i F (o.z + o.x)) =
    leadingMultiplier (Nat.card k) R d Z *
      lieDiscriminantFactor F (Lie.targetMapLinear H.H.i F H.y)

end Inherited

/-- A pair of leading centralizers with a common special base, paired
changes of apartment, and the orbit data for the position decomposition. -/
def LeadingCentralizerStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Admissible v₀ 0 →
  ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Z : ToralPoint D (AlgebraicClosure k)}, ∀ h : remainingRoots R Z ⊂ R,
  ∀ (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z), Y.M.PairedTransporters Y'.M o.g o'.g →
    ∃ (u : Transport (remainingRoots R Z) k) (w₀ : ToralPoint D ℚ)
      (H : Inherited.Centralized o u w₀) (H' : Inherited.Centralized o' u w₀)
      (s : Transport R k) (g : GeometricLie.Points (SeparableClosure F) Y.M.G)
      (g' : GeometricLie.Points (SeparableClosure F') Y'.M.G),
      u.Invariant e ∧ u.Admissible w₀ 0 ∧ H.H.M.PairedTransporters H'.H.M H.h H'.h ∧
      Y.M.PairedTransporters Y'.M g g' ∧ s.Restricts u h.1 ∧
      (∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S) ∧
      H.Aligned h.1 s g ∧ H'.Aligned h.1 s g'

end Langlands.Endoscopy.Weighted.Facet
