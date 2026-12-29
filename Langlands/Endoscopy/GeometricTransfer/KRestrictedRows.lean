import Langlands.Endoscopy.GeometricTransfer.KColumnRestriction
import Langlands.Endoscopy.GeometricTransfer.KCoverRows

/-! # Character shifts from the restriction of a doubled Weil cycle -/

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

/-- Pairings are only compared after division by the pairing at the origin. -/
def Normalized (B : Z.OrbitRows R p m hθ a δ) (s : Bool) (j : J)
    (y : Arrow.Y (moduleOf (torusChoice m E).scTorus) (P).r.ker) : Prop :=
  ∀ i, B.unitFactor j i / B.unitFactor j B.origin = Relative.orient s
    (((F).arrow.pairing.pair (W.lift i).x y / (F).arrow.pairing.pair (W.lift B.origin).x y)⁻¹)

theorem pair_sign (B : Z.OrbitRows R p m hθ a δ) (d : (D).anti) (t : moduleOf E.T)
    (ht : (P).r t = d.val) (i : I) :
    (F).arrow.pairing.pair (W.lift i).x ((F).signCycle d t ht) = classSign m hθ d (B.coord i) := by
  have h : B.coord i = subgroupEquiv m hθ (W.z i).toClass := by
    apply Subtype.ext
    rw [B.coord_eq i _ (W.represents i), subgroupEquiv_apply]
  rw [h]
  exact coverTerm_value m hθ E d t ht _ (W.lift i)

variable {s : Bool} {j k : J} {W}

theorem Normalized.shift
    {y y' : Arrow.Y (moduleOf (torusChoice m E).scTorus) (P).r.ker}
    (d : (D).anti) (t : moduleOf E.T) (ht : (P).r t = d.val)
    (hb : W.Normalized B s j y) (hk : W.Normalized B s k y')
    (hy : (F).arrow.dual.IsCycle y) (hy' : (F).arrow.dual.IsCycle y')
    (hu : ∃ u, y' = y / (F).signCycle d t ht * (F).arrow.dual.boundary u) :
    B.Shift (classSign m hθ d) j k := by
  obtain ⟨u, hu⟩ := hu
  have hz := (F).signCycle_cycle d t ht
  have hd := Arrow.dual_div hy hz
  have hp (i : I) : (F).arrow.pairing.pair (W.lift i).x y =
      (F).arrow.pairing.pair (W.lift i).x y' * classSign m hθ d (B.coord i) := by
    have hx := (W.lift i).cycle
    have he := div_mul_cancel y ((F).signCycle d t ht)
    have h := (F).arrow.pairing.mul_right _ _ _ hx hd hz (by erw [he]; exact hy)
    erw [he, W.pair_sign B d t ht i] at h
    rw [hu, (F).arrow.pairing.change_right _ _ _ hx hd (hu ▸ hy')]
    exact h
  have ho : B.coord B.origin = 1 := B.coord.apply_symm_apply _
  apply shift_of_ratios
  intro i
  rw [hk i, hb i, hp i, hp B.origin, ho, map_one, mul_one, mul_div_right_comm, mul_inv,
    character_inv]
  have fac (x : ℂˣ) : x = classSign m hθ d (B.coord i) * (x * classSign m hθ d (B.coord i)) := by
    rw [mul_left_comm, ← map_mul, class_mul_self, map_one, mul_one]
  cases s <;> simp only [Relative.orient, Bool.false_eq_true, ↓reduceIte, mul_inv, inv_inv,
    character_inv] <;> exact fac _

private theorem oriented_ratio (s : Bool) (c r x z : ℂˣ) :
    (c * Relative.orient s (r * x⁻¹)) / (c * Relative.orient s (r * z⁻¹)) =
      Relative.orient s ((x / z)⁻¹) := by
  rw [mul_div_mul_left_eq_div]
  cases s <;> simp only [Relative.orient, Bool.false_eq_true, ↓reduceIte, mul_inv, inv_inv,
    mul_div_mul_left_eq_div, inv_div_inv, inv_div]

variable {N : Type} [CommGroup N] [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
  (T : Presentation.LiftMap.Factor (enclosingPresentation m hθ E) N)
  (A : (T.arrow (coverLiftMap m hθ E)).Centres)
private local instance : Module.Free ℤ (Additive A.source.pairs) := A.source.lattice.1
private local instance : Module.Finite ℤ (Additive A.source.pairs) := A.source.lattice.2
private local instance : Module.Free ℤ (Additive A.target.pairs) := A.target.lattice.1
private local instance : Module.Finite ℤ (Additive A.target.pairs) := A.target.lattice.2

/-- A doubled relative formula with fixed second argument and constant root
product gives a normalized formula on the covering complex. -/
theorem normalized_of_double {x z : Arrow.X (moduleOf (torusChoice m E).scTorus) N}
    {b : Arrow.Y A.source.pairs A.target.pairs} (h : A.double.geometric.IsCycle (A.relative x z))
    (hb : A.double.dual.IsCycle b) (r : I → RootProduct ℝ)
    (hr : ∀ i, (r i).deltaII = (r B.origin).deltaII) (c : ℂˣ)
    (hf : ∀ i, B.unitFactor j i = c * Relative.orient s ((r i).deltaII *
      (A.double.pairing.pair (A.relative (x * (T.square F).geometric.push (W.lift i).x) z) b)⁻¹)) :
    W.Normalized B s j (A.restriction (T.square F) b) := by
  intro i
  rw [hf, hf, hr i, oriented_ratio, A.ratio (T.square F) h hb (W.lift i).cycle (W.lift B.origin).cycle]

end CoverColumns
end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
