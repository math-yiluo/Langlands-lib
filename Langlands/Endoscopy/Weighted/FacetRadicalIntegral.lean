import Langlands.Endoscopy.Weighted.FacetRadical
import Langlands.Endoscopy.Weighted.FacetRestriction
import Langlands.Endoscopy.Weighted.FacetEndpoint

/-! # Restriction of facet tests along a parabolic radical -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie Classical

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k]

/-- Relative radical volume computed from the common grade orders on a grid
of step `1 / e`. The lattice at depth zero has mass one. -/
def Transport.radicalRatio (t : Transport R k) (w : D.X →ₗ[ℤ] ℤ) (v : ToralPoint D ℚ)
    (d : ℚ) (e : ℕ) : ℝ :=
  let c := ∏ n ∈ Finset.range (d * e).num.natAbs,
    (Nat.card (t.radical w v (min d 0 + (n : ℚ) / e)) : ℝ)
  if d ≤ 0 then c else c⁻¹

/-- Extend the Levi coordinates by zero and average over the positive grade.
The zero extension to the ambient residue space is evaluated on the grade
in the presence of compatible reductions. -/
def Transport.radicalAverage (t : Transport R k) (s : Transport S k) (h : S ⊆ R)
    (w : D.X →ₗ[ℤ] ℤ) (v : ToralPoint D ℚ) (d : ℚ) [Finite (t.grade v d)]
    (φ : t.grade v d → ℂ) (z : s.grade v d) : ℂ :=
  letI := Fintype.ofFinite (t.radical w v d)
  let y : Residues R k := (z.val.1, insertRoots h z.val.2)
  if hy : y ∈ t.grade v d then
    (Fintype.card (t.radical w v d) : ℂ)⁻¹ * ∑ n : t.radical w v d, φ (⟨y, hy⟩ + n.val)
  else 0

/-- The radical lattice volume and the radical integral of an inflated test
at a rational position, with the resulting finite test in the Levi chart. -/
def RadicalIntegralStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {L : Chart S P} (f : C.Coordinates) (b : L.Coordinates)
    (j : L.G ⟶ C.G) (h : S ⊆ R), f.Restricts b h j →
    ∀ (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G)
      [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] (w : D.X →ₗ[ℤ] ℤ),
      C.InApartment ν w → (∀ a : S, w (D.datum.root a) = 0) →
    ∀ (v : ToralPoint D ℚ) (d : ℚ) (e : ℕ), 0 < e → OnGrid e d →
      (∀ a : R, OnGrid e (v (D.datum.root a))) →
      (∀ X a (q : ℚ), P.graded.val ((f.coords X).2 a) = q → OnGrid e q) →
    ∀ (t : Transport R k) (s : Transport S k) [∀ q, Finite (t.grade v q)]
      [Finite (s.grade v d)] (ht : ∀ q, (f.leading v q).range = t.grade v q)
      (hs : (b.leading v d).range = s.grade v d)
      (dN : Measure (C.radicalLie ν)) [dN.IsAddHaarMeasure],
      dN {n | n.val ∈ f.lattice v 0} = 1 →
      dN.real {n | n.val ∈ f.lattice v d} = t.radicalRatio w v d e ∧
      (∀ (Y : RationalLie.Space L.G) (n : C.radicalLie ν),
        Lie.targetMapLinear j F Y + n.val ∈ f.lattice v d ↔
          Y ∈ b.lattice v d ∧ n.val ∈ f.lattice v d) ∧
      ∀ (φ : t.grade v d → ℂ) (Y : RationalLie.Space L.G),
        let rea := fun X => if hx : X ∈ f.lattice v d then
          φ (f.reduce v d t (ht d).le ⟨X, hx⟩) else 0
        let ψ := t.radicalAverage s h w v d φ
        let reaL := fun Z => if hz : Z ∈ b.lattice v d then
          ψ (b.reduce v d s hs.le ⟨Z, hz⟩) else 0
        let test := fun n : C.radicalLie ν => rea (Lie.targetMapLinear j F Y + n.val)
        Integrable test dN ∧ (∫ n, test n ∂dN) = (t.radicalRatio w v d e : ℂ) * reaL Y

end Langlands.Endoscopy.Weighted.Facet
