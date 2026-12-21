import Langlands.Endoscopy.Weighted.LeadingCentralizer
import Langlands.Endoscopy.Weighted.PositionLie
import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.FacetModel

/-! # The position integrals in leading localization -/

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

open ActionOrbital

namespace Inherited.Centralized

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance rm : MeasurableSpace (t.relative e S R) := borel _
private local instance rb : BorelSpace (t.relative e S R) := ⟨rfl⟩

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ w : ToralPoint D ℚ}
  {H : Centralized o u w₀} {l : T ⊆ R} {s : Transport R k}
  {g : GeometricLie.Points (SeparableClosure F) Y.M.G} {J : Residual t v} {JH : Residual u w}

/-- The continuous inclusion of rational points used to pull back the weight. -/
def inclusion (H : Centralized o u w₀) : rationalPoints H.H.C.G →ₜ* rationalPoints Y.C.G :=
  ⟨rationalPoints.map H.j, continuous_rationalPointMap F H.j.hom.hom⟩

/-- The centralizer orbital integral at one position with the ambient weight,
integrated also over the original test compact. -/
def Aligned.positionValue (L : H.Aligned l s g) (U : Y.At J)
    (n : rationalPoints Y.C.G) (D₀ : H.H.At JH) (ψ : u.grade w d → ℂ) : ℂ :=
  positionLieIntegral F H.inclusion U.compact.K (Lie.targetMapLinear Y.i F (o.z + o.x))
    (Lie.targetMapLinear H.H.i F H.y) L.stabilizers n (RationalLie.groupHaar Y.base.model)
    H.measure.ν volume (Y.parabolics.vertices (Y.M.project t e Y.height R) _ o.stabilizes)
    (H.H.f.inflate (D₀.compact.range_eq d) ψ)

/-- Absolute integrability on the product of the centralizer orbit and the
original test compact, before changing the order of integration. -/
def Aligned.PositionIntegrable (L : H.Aligned l s g) (U : Y.At J)
    (n : rationalPoints Y.C.G) (D₀ : H.H.At JH) (ψ : u.grade w d → ℂ) : Prop :=
  let b := Lie.targetMapLinear H.H.i F H.y
  let V₀ := Y.parabolics.vertices (Y.M.project t e Y.height R) _ o.stabilizes
  let f := H.H.f.inflate (D₀.compact.range_eq d) ψ
  Integrable (fun p : LeftQuotient (stabilizer (rationalPoints H.H.C.G) b) × rationalPoints Y.C.G =>
    (arthurWeight volume (V₀ (positionMap H.inclusion L.stabilizers n p)) : ℂ) *
      orbitFunction (rationalPoints H.H.C.G) b f p.1)
    (H.measure.ν.prod ((RationalLie.groupHaar Y.base.model).restrict U.compact.K))

end Inherited.Centralized

/-- Common finite tests on the centralizer and the two position expansions,
including the common compact masses and the integrability of each piece. -/
def LeadingPiecesStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Admissible v₀ 0 → t.Admissible v d → Finite (t.grade v d) →
  ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Z : ToralPoint D (AlgebraicClosure k)}, ∀ h : remainingRoots R Z ⊂ R,
  ∀ (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z), Y.M.PairedTransporters Y'.M o.g o'.g →
  ∀ {J : Residual t v} (U : Y.At J) (U' : Y'.At J) (φ : t.grade v d → ℂ),
    (∀ (h : J.H) x, φ (h • x) = φ x) →
  ∀ {u : Transport (remainingRoots R Z) k} {w₀ : ToralPoint D ℚ}
    {H : Inherited.Centralized o u w₀} {H' : Inherited.Centralized o' u w₀}
    {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G}
    {g' : GeometricLie.Points (SeparableClosure F') Y'.M.G},
    u.Invariant e → u.Admissible w₀ 0 → Y.M.PairedTransporters Y'.M g g' → s.Restricts u h.1 →
  ∀ (L : H.Aligned h.1 s g) (L' : H'.Aligned h.1 s g'),
    ∃ (m : ℕ) (w : Fin m → ToralPoint D ℚ) (JH : ∀ i, Residual u (w i))
      (D₀ : ∀ i, H.H.At (JH i)) (D₀' : ∀ i, H'.H.At (JH i))
      (p : Fin m → rationalPoints Y.C.G) (p' : Fin m → rationalPoints Y'.C.G)
      (ψ : ∀ i, u.grade (w i) d → ℂ),
      (∀ i, s.Admissible (w i) d ∧ u.Admissible (w i) d ∧ Finite (u.grade (w i) d) ∧
        Y.C.CarriesTo (g ≫ Y.i.hom.hom) v (w i) (p i) ∧
        Y'.C.CarriesTo (g' ≫ Y'.i.hom.hom) v (w i) (p' i) ∧
        (D₀ i).volume = (D₀' i).volume ∧
        L.PositionIntegrable U (p i) (D₀ i) (ψ i) ∧
        L'.PositionIntegrable U' (p' i) (D₀' i) (ψ i)) ∧
      U.value (o.z + o.x) o.stabilizes o.measure φ =
        ∑ i, (leadingMultiplier (Nat.card k) R d Z / (D₀ i).volume) •
          L.positionValue U (p i) (D₀ i) (ψ i) ∧
      U'.value (o'.z + o'.x) o'.stabilizes o'.measure φ =
        ∑ i, (leadingMultiplier (Nat.card k) R d Z / (D₀' i).volume) •
          L'.positionValue U' (p' i) (D₀' i) (ψ i)

end Langlands.Endoscopy.Weighted.Facet
