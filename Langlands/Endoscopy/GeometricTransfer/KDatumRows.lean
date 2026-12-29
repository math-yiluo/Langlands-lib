import Langlands.Endoscopy.GeometricTransfer.KFiberRestriction
import Langlands.Endoscopy.GeometricTransfer.KSectionCoordinates
import Langlands.Endoscopy.GeometricTransfer.KRestrictedRows

/-! # Inversion rows from angular changes of real matrix data -/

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

/-- A row represented by the dual coordinates of a normalizing section. -/
def Presented (B : Z.OrbitRows R p m hθ a δ) (s : Bool) (j : J)
    (X : (P).Difference) (U : NormalizingSection G (P).source) (n : RealWeil →* ComplexGL L.n) : Prop :=
  ∃ b, U.Represents n b ∧ (F).arrow.dual.IsCycle (X.project F b) ∧
    W.Normalized B s j (X.project F b)

variable {U X n W} {s : Bool} {j k : J}

section Fiber
variable {H : Type} [CommGroup H] [Module.Free ℤ (Additive H)] [Module.Finite ℤ (Additive H)]
  (T : X.Fiber H) (A : (T.factor.arrow (coverLiftMap m hθ E)).Centres)
private local instance : Module.Free ℤ (Additive (H × (P).r.ker)) := Fiber.lattice.1
private local instance : Module.Finite ℤ (Additive (H × (P).r.ker)) := Fiber.lattice.2
private local instance : Module.Free ℤ (Additive A.source.pairs) := A.source.lattice.1
private local instance : Module.Finite ℤ (Additive A.source.pairs) := A.source.lattice.2
private local instance : Module.Free ℤ (Additive A.target.pairs) := A.target.lattice.1
private local instance : Module.Finite ℤ (Additive A.target.pairs) := A.target.lattice.2

/-- The doubled relative factor formula suffices. The auxiliary multiplier and
reference pair are common to the row. -/
theorem presented_of_fiber {b : Arrow.Y (moduleOf E.T) (moduleOf E.T)} (hu : U.Represents n b)
    {x z : Arrow.X (moduleOf (torusChoice m E).scTorus) (H × (P).r.ker)}
    (h : A.double.geometric.IsCycle (A.relative x z))
    {y : Arrow.Y A.source.pairs A.target.pairs} (hy : A.double.dual.IsCycle y)
    (hp : T.Projects F A y b) (r : I → RootProduct ℝ)
    (hr : ∀ i, (r i).deltaII = (r B.origin).deltaII) (c : ℂˣ)
    (hf : ∀ i, B.unitFactor j i = c * Relative.orient s ((r i).deltaII *
      (A.double.pairing.pair (A.relative (x * (T.factor.square F).geometric.push (W.lift i).x) z) y)⁻¹)) :
    W.Presented B s j X U n := by
  refine ⟨b, hu, hp.cycle hy, ?_⟩
  rw [← hp.restriction]
  exact normalized_of_double T.factor A h hy r hr c hf

end Fiber

theorem Presented.shift (h : W.Presented B s j X U n) (hi : Function.Injective U.torus)
    (ha : ∀ l, (X.q l).val = l / U.θ l) (d : (D).anti) (t : moduleOf E.T) (ht : (P).r t = d.val)
    (hk : W.Presented B s k X (U.variedNormalizingSection X d t ha ht) n) :
    B.Shift (classSign m hθ d) j k := by
  obtain ⟨b, hb, hc, hj⟩ := h
  obtain ⟨b', hb', hc', hk⟩ := hk
  refine Normalized.shift d t ht hj hk hc hc' ⟨1, ?_⟩
  exact (hb.project_varied X F hi ha d t ht hb').trans (Arrow.push_one (F).arrow.dual _)

/-- Only the angular changes of the base row are needed. -/
theorem Presented.selection (h : W.Presented B s B.base X U n) (hi : Function.Injective U.torus)
    (ha : ∀ l, (X.q l).val = l / U.θ l)
    (hrows : ∀ d t ht, ∃ k, W.Presented B s k X (U.variedNormalizingSection X d t ha ht) n) :
    Nonempty (B.Selection I) := by
  have hshift (χ : classSubgroup m hθ →* ℂˣ) : ∃ k, B.Shift χ B.base k := by
    obtain ⟨d, rfl⟩ := classSign_surjective m hθ χ
    obtain ⟨t, ht⟩ := (P).onto d.val
    obtain ⟨k, hk⟩ := hrows d t ht
    exact ⟨k, h.shift hi ha d t ht hk⟩
  choose f hf using hshift
  have hinj : Function.Injective f := by
    intro χ ψ he
    exact (hf χ).unique (he.symm ▸ hf ψ)
  have := finite_classSubgroup m hθ
  have : NeZero (Monoid.exponent (classSubgroup m hθ)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (classSubgroup m hθ) ℂ
  let v := B.coord.trans e.symm.toEquiv
  exact ⟨⟨v.toEmbedding.trans ⟨f, hinj⟩, v, fun t => hf (v t)⟩⟩

end CoverColumns
end KDiagram.OrbitRows
end Langlands.Endoscopy.GeometricTransfer
