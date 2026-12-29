import Langlands.Endoscopy.GeometricTransfer.KReferenceSection
import Langlands.Endoscopy.GeometricTransfer.KCosetCoordinates
import Langlands.Endoscopy.GeometricTransfer.KDatumRows

/-! # Character row selection with equivalent endoscopic data -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer RealPhase RealCycles

namespace KDiagram.OrbitRows
open KFrame KOrbital Transfer
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {p : K.points}
  {m : RegularModel (K.θ p.1) p.2} {hθ : FiniteGeometricOuterOrder (K.θ p.1)}
  {I J : Type} {a : I → Column K} {δ : J → Z.RegularRow R}
  (B : Z.OrbitRows R p m hθ a δ) (E : m.EnclosingTorus)
local notation "P" => (enclosingPresentation m hθ E)
local notation "F" => (coverLiftMap m hθ E)
local notation "D" => (fullCoordinates m hθ)
variable {B E}
private local instance : Module.Free ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).1
private local instance : Module.Finite ℤ (Additive (moduleOf E.T)) := (moduleOf_lattice E.maximal.1).2
private local instance : Module.Free ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).1
private local instance : Module.Finite ℤ (Additive (P).r.ker) :=
  (subgroup_lattice (P).r.ker (moduleOf_lattice E.maximal.1)).2
private local instance : Module.Free ℤ (Additive (moduleOf (torusChoice m E).scTorus)) :=
  (moduleOf_lattice (torusChoice m E).scPreimage_isTorus).1
private local instance : Module.Finite ℤ (Additive (moduleOf (torusChoice m E).scTorus)) :=
  (moduleOf_lattice (torusChoice m E).scPreimage_isTorus).2

namespace CoverColumns
variable (W : CoverColumns m hθ E a)
open Langlands.Weil.Archimedean Parameter Presentation.Difference
variable {L : Langlands.Endoscopy.Data.TwistedMatrixLGroup RealWeil}
  {α : RealWeil → ComplexGL L.n} {G : Langlands.Endoscopy.Data.EndoscopicDatum L α}
  (U : NormalizingSection G (enclosingPresentation m hθ E).source)
  (X : (enclosingPresentation m hθ E).Difference) (n : RealWeil →* ComplexGL L.n)

local notation "Datum" => Langlands.Endoscopy.Data.EndoscopicDatum L α
local notation "Ctr" => Langlands.Endoscopy.Data.center L.toMatrixLGroup

/-- A normalized row with coordinates taken in a torus-conjugate datum. -/
def CosetRow (B : Z.OrbitRows R p m hθ a δ) (s : Bool) (j : J)
    (X : (P).Difference) (G : Datum) (u : ComplexDual (moduleOf E.T) →* ComplexGL L.n)
    (n : RealWeil →* ComplexGL L.n) : Prop :=
  ∃ G' x b, G.IsEquivalence G' (u x) ∧ CosetCoordinates G' u n b ∧
    (F).arrow.dual.IsCycle (X.project F b) ∧ W.Normalized B s j (X.project F b)

variable {U X n W} {s : Bool} {j : J}

section Fiber
variable {H : Type} [CommGroup H] [Module.Free ℤ (Additive H)] [Module.Finite ℤ (Additive H)]
  (T : X.Fiber H) (A : (T.factor.arrow (coverLiftMap m hθ E)).Centres)
private local instance : Module.Free ℤ (Additive (H × (P).r.ker)) := Fiber.lattice.1
private local instance : Module.Finite ℤ (Additive (H × (P).r.ker)) := Fiber.lattice.2
private local instance : Module.Free ℤ (Additive A.source.pairs) := A.source.lattice.1
private local instance : Module.Finite ℤ (Additive A.source.pairs) := A.source.lattice.2
private local instance : Module.Free ℤ (Additive A.target.pairs) := A.target.lattice.1
private local instance : Module.Finite ℤ (Additive A.target.pairs) := A.target.lattice.2

/-- The projection of the doubled auxiliary factor supplies both the cycle
condition and the normalized row. -/
theorem cosetRow_of_fiber {G' : Datum} {u : ComplexDual (moduleOf E.T) →* ComplexGL L.n}
    (v : ComplexDual (moduleOf E.T)) (he : G.IsEquivalence G' (u v))
    {b : Arrow.Y (moduleOf E.T) (moduleOf E.T)} (hu : CosetCoordinates G' u n b)
    {x z : Arrow.X (moduleOf (torusChoice m E).scTorus) (H × (P).r.ker)}
    (h : A.double.geometric.IsCycle (A.relative x z))
    {y : Arrow.Y A.source.pairs A.target.pairs} (hy : A.double.dual.IsCycle y)
    (hp : T.Projects F A y b) (r : I → RootProduct ℝ)
    (hr : ∀ i, (r i).deltaII = (r B.origin).deltaII) (c : ℂˣ)
    (hf : ∀ i, B.unitFactor j i = c * Relative.orient s ((r i).deltaII *
      (A.double.pairing.pair (A.relative (x * (T.factor.square F).geometric.push (W.lift i).x) z) y)⁻¹)) :
    W.CosetRow B s j X G u n := by
  refine ⟨G', v, b, he, hu, hp.cycle hy, ?_⟩
  rw [← hp.restriction]
  exact normalized_of_double T.factor A h hy r hr c hf

end Fiber

theorem Normalized.of_boundary
    {y y' : Arrow.Y (moduleOf (torusChoice m E).scTorus) (P).r.ker}
    (hr : W.Normalized B s j y') (hy : (F).arrow.dual.IsCycle y)
    (hc : (F).arrow.dual.IsCycle y') (v : ComplexDual (P).r.ker)
    (e : y' = y * (F).arrow.dual.boundary v) : W.Normalized B s j y := by
  subst y'
  intro i
  rw [hr i, (F).arrow.pairing.change_right _ _ _ (W.lift i).cycle hy hc,
    (F).arrow.pairing.change_right _ _ _ (W.lift B.origin).cycle hy hc]

theorem CosetRow.presented (H : U.TorusChart) (Q : ReferenceSection L (P).source U.torus U.θ)
    (ha : ∀ l, (X.q l).val = l / U.θ l) (hk : X.KillsIntersection G U.torus)
    (hz : ∀ y, U.torus y ∈ Ctr → dualMap (F).a y = 1)
    (h : W.CosetRow B s j X G U.torus Q.n) : W.Presented B s j X U Q.n := by
  obtain ⟨G', x, b, he, hb, hc, hr⟩ := h
  have hu := U.represents_comparison Q H
  have hy := U.comparison_cycle H Q X F ha hz
  exact ⟨_, hu, hy, hr.of_boundary hy hc _ (hu.project_equivalent F ha hk hz hb x he)⟩

/-- Representatives and equivalences may be chosen afresh for each angular change. -/
theorem CosetRow.selection (H : U.TorusChart) (Q : ReferenceSection L (P).source U.torus U.θ)
    (ha : ∀ l, (X.q l).val = l / U.θ l) (hk : X.KillsIntersection G U.torus)
    (hz : ∀ y, U.torus y ∈ Ctr → dualMap (F).a y = 1)
    (h : W.CosetRow B s B.base X G U.torus Q.n)
    (hrows : ∀ d t ht, X.KillsIntersection (U.variedDatum X d t ha ht) U.torus ∧
      ∃ k, W.CosetRow B s k X (U.variedDatum X d t ha ht) U.torus Q.n) :
    Nonempty (B.Selection I) := by
  apply (h.presented H Q ha hk hz).selection H.inj ha
  intro d t ht
  obtain ⟨hker, k, hr⟩ := hrows d t ht
  let V := U.variedNormalizingSection X d t ha ht
  have hv : V.TorusChart := ⟨H.inj, H.centralizer, H.coordinate⟩
  exact ⟨k, hr.presented hv Q ha hker hz⟩

end CoverColumns
end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
