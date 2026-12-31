import Langlands.Endoscopy.Weighted.FacetLeviOrbit
import Langlands.Endoscopy.Weighted.FacetMotionPaired
import Langlands.Endoscopy.Weighted.FacetPairedMoveAllProof
import Langlands.Endoscopy.Weighted.FacetExtensionProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof

/-! # Comparing parabolic orbits of cell targets via rational motion in Levi charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- A Levi point carrying `w₁` to `w₂` in the
first field gives one in the second field. -/
theorem Inherited.Parabolic.carries_transfer
    (hM : FacetMotionStatement.{i,x,y,r,u,u'})
    (hE : FacetExtensionStatement.{i,x,y,r,u}) (hE' : FacetExtensionStatement.{i,x,y,r,u'})
    {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    (J : Y.Parabolic T q) (J' : Y'.Parabolic T q) {w₁ w₂ : ToralPoint D ℚ}
    (hw₁ : t.Position w₁) (hw₂ : t.Position w₂) {l : rationalPoints J.L.G}
    (hl : Y.C.Carries w₁ w₂ (rationalPoints.map J.l l)) :
    ∃ l' : rationalPoints J'.L.G, Y'.C.Carries w₁ w₂ (rationalPoints.map J'.l l') := by
  have hlL : J.L.Carries w₁ w₂ l :=
    (hE hN hD W t Y.words Y.realizes J.sub J.l J.restricts w₁ w₂ hw₁ hw₂ l).mp hl
  obtain ⟨s, hs, hLs⟩ := subsystemTransportStatement Y.realizes J.restricts
  obtain ⟨s', hs', hLs'⟩ := subsystemTransportStatement Y'.realizes J'.restricts
  obtain rfl := hs.unique hs'
  obtain ⟨f⟩ := coordinatesStatement hLs
  obtain ⟨b⟩ := coordinatesStatement hLs'
  obtain ⟨τ, g, h, -, hh⟩ := hM hN hD f b W s (Y.words.restrict J.restricts)
    (Y'.words.restrict J'.restricts) hLs hLs' w₁ w₂ (hs.position hw₁) (hs.position hw₂)
    ⟨l, hlL⟩
  exact ⟨h, (hE' hN hD W t Y'.words Y'.realizes J'.sub J'.l J'.restricts w₁ w₂ hw₁ hw₂ h).mpr
    hh.carries⟩

/-- The Levi orbit comparison follows from rational motion between the Levi charts of the
two fields and the comparison of motion in a full-rank subsystem with motion in the ambient
chart, each in both fields. -/
theorem leviOrbitComparison_of_motion
    (hM : FacetMotionStatement.{i,x,y,r,u,u'}) (hM' : FacetMotionStatement.{i,x,y,r,u',u})
    (hE : FacetExtensionStatement.{i,x,y,r,u}) (hE' : FacetExtensionStatement.{i,x,y,r,u'}) :
    LeviOrbitComparisonStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ N
    hN hD he hv₀ Y Y' J J' w₁ w₂ hw₁ hw₂
  constructor
  · rintro ⟨l, hl⟩
    exact Inherited.Parabolic.carries_transfer hM hE hE' hN hD J J' hw₁ hw₂ hl
  · rintro ⟨l, hl⟩
    exact Inherited.Parabolic.carries_transfer hM' hE' hE hN hD J' J hw₁ hw₂ hl

/-- Rational motion and extension in the Levi charts imply the parabolic comparison. -/
theorem cellOrbitComparison_of_motion
    (hM : FacetMotionStatement.{i,x,y,r,u,u'}) (hM' : FacetMotionStatement.{i,x,y,r,u',u})
    (hE : FacetExtensionStatement.{i,x,y,r,u}) (hE' : FacetExtensionStatement.{i,x,y,r,u'}) :
    CellOrbitComparisonStatement.{i,x,y,r,u,u',w} :=
  cellOrbitComparison_of_leviOrbitComparison (leviOrbitComparison_of_motion hM hM' hE hE')

/-- A parabolic carries one realized cell target to another over the first field
if and only if the corresponding parabolic does so over the second field. -/
theorem cellOrbitComparison : CellOrbitComparisonStatement.{i,x,y,r,u,u',w} :=
  cellOrbitComparison_of_motion
    (facetMotion_of_pairedMoveAll facetPairedMoveAll)
    (facetMotion_of_pairedMoveAll facetPairedMoveAll)
    facetExtensionStatement facetExtensionStatement

end Langlands.Endoscopy.Weighted.Facet
