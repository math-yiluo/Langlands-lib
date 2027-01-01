import Langlands.Endoscopy.Weighted.CurveOrbitCoordinates
import Langlands.Endoscopy.Weighted.OrdinaryPlace

/-! # Ordinary completed orbits in the curve presentation -/

noncomputable section
universe u v w a b c
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open FrameDiagram CyclicTwists LangSubgroup LangSubgroup.IndexedOrbits
attribute [local instance] placeAlgebra Langlands.LocalField.Laurent.valuativeRel
  Langlands.Henniart.Laumon.laurentSeriesAlgebra
variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] (δ : ∀ x : Places X, Coordinate X x.val)
  {n : Places X → ℕ} (B : ∀ x, BranchChoice X x (n x)) (H : CommGroupScheme X.left)

private local instance finitePlace (x : Places X) : Finite (X.left.residueField x.val) := by
  have := place_finite X x
  exact Module.finite_of_finite k

/-- Local ordinary charts identified with the generic fibres of the discs.
The extension condition is imposed only away from finitely many places. -/
structure OrdinaryPlaces where
  P : ∀ x : Places X, OrdinaryPlace.{u,v,w,a,b,c} (LaurentSeries (X.left.residueField x.val))
  iso : ∀ x, (P x).chart.T.toGrp ≅ (baseChange (Spec.algebraMap
    (PowerSeries (X.left.residueField x.val)) (LaurentSeries (X.left.residueField x.val)))).obj
      (discGroup X δ x H.toGrp)
  good : ∀ᶠ x in cofinite, (P x).ExtendsToModel (iso x)

namespace OrdinaryPlaces
variable {X δ H} (D : OrdinaryPlaces X δ H)

@[instance_reducible] private def coeffAlgebra (x : Places X) : Algebra (X.left.residueField x.val)
    (AlgebraicClosure k) := (B x).embedding.toRingHom.toAlgebra

omit [Finite k] [SmoothOfRelativeDimension 1 X.hom] in
private theorem coeffClosure (x : Places X) :
    @IsAlgClosure (X.left.residueField x.val) (AlgebraicClosure k) _ _ (coeffAlgebra B x) _ := by
  let := coeffAlgebra B x
  let : IsScalarTower k (X.left.residueField x.val) (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun z => ((B x).embedding.commutes z).symm
  exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) _⟩

/-- Use the chosen residue embedding for the Laurent expansion at this place. -/
def point (x : Places X) : (D.P x).center ≃*
    (Loop.loop (discGroup X δ x H.toGrp)).obj (B x).coeff := by
  letI := coeffAlgebra B x
  let := coeffClosure B x
  exact (D.P x).point (D.iso x) (AlgebraicClosure k)

/-- The ordinary charts supply the single-branch coordinates of the curve. -/
def coordinates : OrbitCoordinates X δ B H (fun x => (D.P x).orbits) where
  point := D.point B
  frob x t := by
    let := coeffAlgebra B x
    let := coeffClosure B x
    exact (D.P x).point_action (D.iso x) (AlgebraicClosure k) t
  integral := by
    filter_upwards [D.good] with x hx
    let := coeffAlgebra B x
    let := coeffClosure B x
    exact (D.P x).point_integral (D.iso x) (AlgebraicClosure k) hx

local notation "F₀" => fun x : Places X => LaurentSeries (X.left.residueField (Subtype.val x))
local notation "E₀" => LaurentSeries (AlgebraicClosure k)
local notation "H₀" => familyGroup X H.toGrp (GeometricPicard.test k)
local notation "R₀" => IndexedOrbits.family
  (fun x => IndexedOrbits.cycle (OrdinaryPlace.orbits (D.P x)) (n x))

/-- Extension of the local Laurent field at the specified first embedding. -/
def toLocal (x : Places X) : Spec (.of E₀) ⟶ Spec (.of ((F₀) x)) := by
  letI := coeffAlgebra B x
  exact Spec.algebraMap ((F₀) x) E₀

/-- The local torus as a scheme over the original curve group. -/
def toCurveGroup (x : Places X) : (D.P x).chart.T.X.left ⟶ H.X.left :=
  CompletedLoops.intoModel (D.iso x) ≫ pullback.fst H.X.hom (coordMap X δ x)

/-- Extend the rational torus points to the completed unramified field. -/
abbrev extend (x : Places X) :
    rationalPoints (D.P x).chart.T.toGrp →* (D.P x).center :=
  rationalExtend ((F₀) x) (CompletedField ((F₀) x)) (D.P x).chart.T.toGrp

theorem point_extend (x : Places X) (t : rationalPoints (D.P x).chart.T.toGrp) :
    (baseChangePointsEquiv (coordMap X δ x) H.toGrp (Loop.puncturedSpec (B x).coeff)
      ((D.coordinates B).point x (D.extend x t))).left =
      toLocal B x ≫ t.left ≫ D.toCurveGroup x := by
  let := coeffAlgebra B x
  let := coeffClosure B x
  have h := (D.P x).point_extend (D.iso x) (AlgebraicClosure k) t
  exact congrArg (fun p => p ≫ pullback.fst H.X.hom (coordMap X δ x)) h

variable [IsAffineHom H.X.hom] [IsSeparated X.hom] [IsIntegral (geom X)]
  [NoetherianSpace (geom X)] [Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom]

/-- Test principality on tuples of extended local rational points by comparing
the underlying scheme maps to the original curve group on all branches. -/
theorem principal_diagonal (z : (R₀).center)
    (t : ∀ x, rationalPoints (D.P x).chart.T.toGrp)
    (hz : ∀ x i, z x i = D.extend x (t x)) :
    z ∈ principal X δ (D.coordinates B).coordinates ↔
      ∃ p : generic X ⟶ (H₀).X, ∀ x i,
        toLocal B x ≫ (t x).left ≫ D.toCurveGroup x =
          (Loop.puncturedSpecMap ((B x).project i)).left ≫ (branch X δ x).left ≫
            (baseChangePointsEquiv (family X (GeometricPicard.test k)).hom H.toGrp
              (generic X) p).left := by
  refine ((D.coordinates B).principal_iff z).trans ?_
  refine exists_congr fun p => forall_congr' fun x => forall_congr' fun i => ?_
  let E := baseChangePointsEquiv (coordMap X δ x) H.toGrp (Loop.puncturedSpec (B x).coeff)
  have h₁ := (congrArg (fun u => (E ((D.coordinates B).point x u)).left)
    (hz x i)).trans (D.point_extend B x (t x))
  have h₂ := (B x).chart_rational δ H.toGrp p i
  constructor
  · intro h
    exact h₁.symm.trans ((congrArg (fun u => (E u).left) h).trans h₂)
  · intro h
    exact E.injective (Over.OverMorphism.ext (h₁.trans (h.trans h₂.symm)))

end OrdinaryPlaces
end Langlands.Endoscopy.Weighted.CurveFrame
