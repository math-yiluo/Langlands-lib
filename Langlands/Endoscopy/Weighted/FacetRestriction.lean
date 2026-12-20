import Langlands.Endoscopy.Weighted.FacetReduction

/-! # Restriction to a reductive subgroup with the same torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k]

/-- The entire torus remains, along with the transport of the indicated lines. -/
structure Transport.Restricts (t : Transport R k) (s : Transport S k) (h : S ⊆ R) : Prop where
  weight (τ : TameOperator k) : s.weight τ = t.weight τ
  index (τ : TameOperator k) (a : S) :
    Set.inclusion h (s.index τ a) = t.index τ (Set.inclusion h a)
  shift (τ : TameOperator k) (a : S) : s.shift τ a = t.shift τ (Set.inclusion h a)
  residue (τ : TameOperator k) (a : S) : s.residue τ a = t.residue τ (Set.inclusion h a)

theorem Transport.Restricts.position {t : Transport R k} {s : Transport S k} {h : S ⊆ R}
    (hs : t.Restricts s h) {v : ToralPoint D ℚ} (hv : t.Position v) : s.Position v := by
  intro τ a
  have e := hv τ (Set.inclusion h a)
  rw [← hs.index, ← hs.shift] at e
  exact e

/-- Extend by zero on all omitted roots. -/
def insertRoots (_h : S ⊆ R) {L : Type*} [Zero L] (z : S → L) (a : R) : L := by
  classical
  exact if ha : a.val ∈ S then z ⟨a.val, ha⟩ else 0

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {E : Chart S P}

local notation "K" => SeparableClosure F

/-- A reductive subgroup containing the chart torus with exactly the Lie
root spaces indexed by `S`. This condition uses only the ambient chart. -/
structure Chart.Subsystem (C : Chart R P) (S : Set D.I)
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] (j : H ⟶ C.G) : Prop where
  subset : S ⊆ R
  closed : IsClosedSubgroup j
  reductive : IsConnectedReductive H
  torus (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ b : GeometricLie.Points K H, b ≫ j.hom.hom = C.point a
  lie (X : ToralPoint D K) (z : R → K) :
    C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear j K) ↔
      ∀ a : R, a.val ∉ S → z a = 0

/-- The two geometric charts agree on torus points with every character
value preserved and on the surviving tangent coordinates. -/
structure Chart.Restricts (C : Chart R P) (E : Chart S P) (h : S ⊆ R) (j : E.G ⟶ C.G) : Prop where
  closed : IsClosedSubgroup j
  torus (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ b : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K, E.point b ≫ j.hom.hom = C.point a ∧
      ∀ χ : D.X, Lie.characterValue (E.L.weight χ) b = Lie.characterValue (C.L.weight χ) a
  expand (X : ToralPoint D K) (z : S → K) :
    Lie.targetMapLinear j K (E.expand (X, z)) = C.expand (X, insertRoots h z)

/-- Exact pullback of the lattices and compatibility of leading terms. -/
structure Chart.Coordinates.Restricts (f : C.Coordinates) (b : E.Coordinates)
    (h : S ⊆ R) (j : E.G ⟶ C.G) : Prop where
  coords (X : RationalLie.Space E.G) : f.coords (Lie.targetMapLinear j F X) =
    ((b.coords X).1, insertRoots h (b.coords X).2)
  lattice (v : ToralPoint D ℚ) (d : ℚ) (X : RationalLie.Space E.G) :
    Lie.targetMapLinear j F X ∈ f.lattice v d ↔ X ∈ b.lattice v d
  strict (v : ToralPoint D ℚ) (d : ℚ) (X : RationalLie.Space E.G) :
    Lie.targetMapLinear j F X ∈ f.strict v d ↔ X ∈ b.strict v d
  leading (v : ToralPoint D ℚ) (d : ℚ) (X : b.lattice v d) :
    f.leading v d ⟨Lie.targetMapLinear j F X.val, (lattice v d _).mpr X.property⟩ =
      ((b.leading v d X).1, insertRoots h (b.leading v d X).2)

end Langlands.Endoscopy.Weighted.Facet
