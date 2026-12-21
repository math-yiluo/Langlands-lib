import Langlands.Endoscopy.Weighted.LeadingPieces
import Langlands.Endoscopy.Weighted.CoverMeasures
import Langlands.Endoscopy.Weighted.RationalLieStabilizer

/-! # Substituting the centralizer test and compact mass at a leading position -/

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
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}

namespace Inherited.Centralized

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ w : ToralPoint D ℚ}
  {H : Centralized o u w₀} {l : T ⊆ R} {s : Transport R k}
  {g : GeometricLie.Points (SeparableClosure F) Y.M.G} {J : Residual t v} {JH : Residual u w}

variable (L : H.Aligned l s g) (U : Y.At J) (D₀ : H.H.At JH)
  {n : rationalPoints Y.C.G} {τ : u.grade w d →+ t.grade v d}

/-- The leading toral translation on the centralizer grade. -/
def Aligned.gradePoint (L : H.Aligned l s g) (D₀ : H.H.At JH) : u.grade w d := by
  refine ⟨(Z, 0), ?_⟩
  obtain ⟨z, _, _, hz⟩ := L.lift
  obtain ⟨hw, h⟩ := hz w
  rw [← D₀.compact.range_eq]
  exact ⟨⟨z, hw⟩, h⟩

/-- The compact in the mass denominator is the full fixer of the new position. -/
theorem positionMass_eq_volume
    (hm : LeadingMove Y.f H.H.f H.j U.compact.K (g ≫ Y.i.hom.hom) n τ) :
    positionMass H.inclusion.toMonoidHom U.compact.K n (RationalLie.groupHaar H.H.base.model) =
      D₀.volume := by
  unfold positionMass Inherited.At.volume
  congr 1
  ext a
  exact (hm.fixer a).trans (D₀.full a).symm

/-- Pull back an invariant test by the actual rational orbit map on the double coset. -/
theorem Aligned.inflate_eq (htest : LeadingTestStatement.{i,x,y,r,u})
    (hm : LeadingMove Y.f H.H.f H.j U.compact.K (g ≫ Y.i.hom.hom) n τ)
    (φ : t.grade v d → ℂ) (hφ : ∀ (h : J.H) a, φ (h • a) = φ a)
    (a : rationalPoints H.H.C.G) (k₀ : rationalPoints Y.C.G) (hk : k₀ ∈ U.compact.K) :
    Y.f.inflate (U.compact.range_eq d) φ
        ((H.inclusion a * n * k₀)⁻¹ • Lie.targetMapLinear Y.i F (o.z + o.x)) =
      H.H.f.inflate (D₀.compact.range_eq d) (leadingTest τ (L.gradePoint D₀) φ)
        (a⁻¹ • Lie.targetMapLinear H.H.i F H.y) := by
  obtain ⟨z, hj, hz, h⟩ := L.lift
  obtain ⟨hw, hred⟩ := h w
  have hx : Lie.targetMapLinear H.j F (z + Lie.targetMapLinear H.H.i F H.y) =
      Lie.targetMapLinear Y.i F (o.z + o.x) := by
    rw [map_add, hj, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, H.square,
      Lie.targetMapLinear_comp, LinearMap.comp_apply, H.residual, map_add]
  rw [← hx]
  exact (htest J τ (L.gradePoint D₀) φ hφ Y.f H.H.f U.compact (D₀.compact.range_eq d)
    H.j n hm.grade ⟨z, hw⟩ hred hz (Lie.targetMapLinear H.H.i F H.y) a k₀ hk).2

open ActionOrbital

private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance qm [LocallyOfFiniteType G.X.hom] (A : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient A) := borel _
private local instance qb [LocallyOfFiniteType G.X.hom] (A : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient A) := ⟨rfl⟩
private local instance rm : MeasurableSpace (t.relative e S R) := borel _
private local instance rb : BorelSpace (t.relative e S R) := ⟨rfl⟩

variable [FiniteDimensional ℝ V]

/-- The analytic input for a single test, before cutting the orbit into positions. -/
def Converges (o : Y.LeadingInput d Z) (U : Y.At J) (φ : t.grade v d → ℂ) : Prop :=
  let x := Lie.targetMapLinear Y.i F (o.z + o.x)
  let f := Y.f.inflate (U.compact.range_eq d) φ
  let V₀ := Y.parabolics.vertices (Y.M.project t e Y.height R) _ o.stabilizes
  let a := arthurIntegrand volume V₀ (orbitFunction (rationalPoints Y.C.G) x f)
  Measurable a ∧ Integrable a o.measure.ν

/-- Specialize double-coset integration in one field to any given covering
list of leading moves and the full models at its destination positions. -/
theorem Aligned.sum_positions
    (htest : LeadingTestStatement.{i,x,y,r,u})
    (hpos : PositionLieStatement.{u,u,u,u,u,0,w,0})
    (φ : t.grade v d → ℂ) (hφ : ∀ (a : J.H) x, φ (a • x) = φ x)
    (hf : Converges o U φ)
    {m : ℕ} {w : Fin m → ToralPoint D ℚ} {JH : ∀ i, Residual u (w i)}
    (D₀ : ∀ i, H.H.At (JH i)) (p : Fin m → rationalPoints Y.C.G)
    (τ : ∀ i, u.grade (w i) d →+ t.grade v d)
    (hp : PositionList (rationalPoints.map H.j) U.compact.K
      {a | a⁻¹ • Lie.targetMapLinear Y.i F (o.z + o.x) ∈ Y.f.lattice v d} p)
    (hm : ∀ i, LeadingMove Y.f H.H.f H.j U.compact.K (g ≫ Y.i.hom.hom) (p i) (τ i)) :
    let ψ := fun i => leadingTest (τ i) (L.gradePoint (D₀ i)) φ
    (∀ i, L.PositionIntegrable U (p i) (D₀ i) (ψ i)) ∧
    U.value (o.z + o.x) o.stabilizes o.measure φ =
      ∑ i, (leadingMultiplier (Nat.card k) R d Z / (D₀ i).volume) •
        L.positionValue U (p i) (D₀ i) (ψ i) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F Y.C.G
  let := rationalPoint_locallyCompactSpace F Y.C.G
  let := rationalPoint_secondCountableTopology F Y.C.G
  let := rationalPoint_t2Space F H.H.C.G
  let := rationalPoint_locallyCompactSpace F H.H.C.G
  let := rationalPoint_secondCountableTopology F H.H.C.G
  have : IsClosedImmersion H.j.hom.hom.left := H.ambient_closed
  have hj : Topology.IsClosedEmbedding H.inclusion := isClosedEmbedding_rationalPointMap F H.j.hom.hom
  have := RationalLie.haar_right Y.C.redG (RationalLie.groupHaar Y.base.model)
  have hc := (RationalLie.stabilizerStatement H.H.C.G (Lie.targetMapLinear H.H.i F H.y)).1
  let ψ := fun i => leadingTest (τ i) (L.gradePoint (D₀ i)) φ
  let f := Y.f.inflate (U.compact.range_eq d) φ
  let x := Lie.targetMapLinear Y.i F (o.z + o.x)
  have hcover (a : rationalPoints Y.C.G) (ha : f (a⁻¹ • x) ≠ 0) :
      ∃ i, a ∈ positionPiece H.inclusion.toMonoidHom U.compact.K (p i) := by
    apply hp.covers
    by_contra h
    exact ha (dite_eq_right h)
  obtain ⟨hi, he⟩ := hpos F H.inclusion hj (RationalLie.groupHaar Y.base.model)
    (RationalLie.groupHaar H.H.base.model) U.compact.K U.compact.isOpen U.compact.isCompact
    x (Lie.targetMapLinear H.H.i F H.y) hc L.stabilizers o.measure.dt H.measure.dt L.haar
    o.measure.ν H.measure.ν o.measure.compatible H.measure.compatible volume
    (Y.parabolics.vertices (Y.M.project t e Y.height R) _ o.stabilizes) f p
    (fun i => H.H.f.inflate ((D₀ i).compact.range_eq d) (ψ i)) _ L.discriminant
    hp.disjoint hcover (fun i => L.inflate_eq U (D₀ i) htest (hm i) φ hφ) hf.1 hf.2
  refine ⟨hi, he.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [positionMass_eq_volume U (D₀ i) (hm i)]
  rfl

end Inherited.Centralized

end Langlands.Endoscopy.Weighted.Facet
