import Langlands.Endoscopy.Weighted.LocalFaceStandard
import Langlands.Endoscopy.Weighted.LocalFaceIndependence
import Langlands.Endoscopy.Weighted.StandardLieChart

/-! # Comparing a local face with another presentation of its Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie LeviDescentActual
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {D' : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    {C' : LocalLevi π ρ' S'} {e' : V ≃ₗ[ℝ] RealCocharacters D'}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)
    (U' : LocalLieFamily C' e') (b' : RegularParameter π ρ' S')

local notation "λ₀" => C.modelVector h ν
local notation "L₀" => C.B.cellLevi (λ₀)
local notation "ι₀" => C.B.cellLeviHom (λ₀)
local notation "R₀" => U.faceRow h ν hs b
local notation "X₀" => U'.family.data b'
local notation "W" => relativeFlat e ρ S (InvariantCut.Direction.zeros (C.direction ν))
local notation "W'" => relativeFlat e' ρ' S' Set.univ

/-- An integral identification of groups and lattices with the matching of
rational classes. The correction of each representative lies in the Levi. -/
structure FaceIso where
  iso : (L₀) ≅ C'.G
  unit : rationalPoints.map iso.hom ⁻¹' C'.B.integralPoints =
    rationalPoints.map (ι₀) ⁻¹' C.B.integralPoints
  lattice : ∀ z : Space (L₀), Lie.targetMapLinear iso.hom F z ∈ RationalLie.lattice C'.B ↔
    Lie.targetMapLinear (ι₀) F z ∈ RationalLie.lattice C.B
  classes : LeviClasses (U.y b) ≃ LeviClasses (U'.y b')
  r : LeviClasses (U.y b) → rationalPoints C'.M
  point : ∀ c, rationalPoints.map C'.i (r c) •
    Lie.targetMapLinear iso.hom F (U.facePoint h ν hs b c) = (X₀).point (classes c)

namespace FaceIso

variable {U h ν hs b U' b'} (T : U.FaceIso h ν hs b U' b')

def chart (c : LeviClasses (U.y b)) :
    (R₀).row.StandardChart (X₀) c (T.classes c) where
  group := cellPointsEquiv T.iso
  lie := { Lie.targetEquiv T.iso F with
    map_lie' := fun {x y} => Lie.targetMapLinear_lie T.iso.hom x y }
  action g y := (smul_targetMapLieHom T.iso.hom g y).symm
  lattice := T.lattice
  unit := (C'.B.integralPoints : Set (rationalPoints C'.G))
  measurable := C'.B.isOpen_integralPoints_localField.measurableSet
  source := by
    change (R₀).dl (rationalPoints.map T.iso.hom ⁻¹' C'.B.integralPoints) = 1
    rw [T.unit]
    exact (R₀).mass
  target := groupHaar_self C'.B
  r := rationalPoints.map C'.i (T.r c)
  rational := ⟨RationalLie.conjugation C'.G _, fun _ => rfl⟩
  point := T.point c

/-- The unprojected negative heights for refining charts and for charts
of the smaller group, expressed in common cocharacter coordinates. -/
def Heights : Prop :=
  ∀ g : rationalPoints (L₀),
    Set.range (fun a : C.refinements ν =>
      (LeviHeight.lift C.P C.L ρ e U.height
        (-(C.parabolics.chart a.val).height (rationalPoints.map (ι₀) g))).val) =
    Set.range (fun a => (LeviHeight.lift C'.P C'.L ρ' e' U'.height
      (-(C'.parabolics.chart a).height (rationalPoints.map T.iso.hom g))).val)

private def reindex {P Q : Submodule ℝ V} (h : P = Q) : P ≃ₗᵢ[ℝ] Q :=
  { LinearEquiv.ofEq _ _ h with norm_map' := fun _ => rfl }

private theorem ranges {P Q : Submodule ℝ V} (h : P = Q) {I J : Type*}
    (x : I → V) (y : J → V) (hr : Set.range x = Set.range y) (s : P) (t : Q) :
    ∃ u : Q, Set.range (fun j => Q.orthogonalProjectionOnto (y j) - t) =
      Set.range (fun i => u + reindex h (P.orthogonalProjectionOnto (x i) - s)) := by
  subst Q
  refine ⟨s - t, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hr.symm.subset (Set.mem_range_self j)
    refine ⟨i, ?_⟩
    change s - t + (P.orthogonalProjectionOnto (x i) - s) = _
    rw [hi]
    abel
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hr.subset (Set.mem_range_self i)
    refine ⟨j, ?_⟩
    change P.orthogonalProjectionOnto (y j) - t =
      s - t + (P.orthogonalProjectionOnto (x i) - s)
    rw [hj]
    abel

theorem term (hu : U.Standard) (hu' : U'.Standard) (hf : (W) = (W')) (ht : T.Heights)
    (c : LeviClasses (U.y b)) :
    (X₀).term (U'.measures b') (T.classes c) =
      (R₀).row.term (U.faceMeasures h ν hs b) c := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let : T2Space (X₀).G := rationalPoint_t2Space F C'.G
  let : SecondCountableTopology (X₀).G := rationalPoint_secondCountableTopology F C'.G
  let : (X₀).dg.IsMulRightInvariant := haar_right C'.redG (groupHaar C'.B)
  let : MeasurableSpace (W) := borel _
  let : BorelSpace (W) := ⟨rfl⟩
  let : MeasurableSpace (W') := borel _
  let : BorelSpace (W') := ⟨rfl⟩
  refine LieDescentRow.Coordinates.integral ((T.chart c).coordinates
    (U.faceMeasures_standard h ν hs b hu) (hu' b') (reindex hf).toLinearEquiv
    (reindex hf).measurePreserving.map_eq.symm ?_)
  intro g
  let a := rationalPoints.map (ι₀) g
  let a' := rationalPoints.map T.iso.hom g
  let p := LeviHeight.project C'.P C'.L ρ' e' U'.height
  let f := C'.parabolics.vertex p
  let l := rationalPoints.map C'.i (T.r c)
  have hm : (fun i => f (l * a') i - f (l * a') 0) = fun i => f a' i - f a' 0 := by
    funext i
    simp only [f, l, LocalParabolics.vertex_mul, add_sub_add_left_eq_sub]
  change ∃ u : (W'), Set.range (fun i => f (l * a') i - f (l * a') 0) =
    Set.range (fun i : C.refinements ν => u + reindex hf
      (C.parabolics.vertex (U.faceProject ν) a i.val - C.parabolics.vertex (U.faceProject ν) a 0))
  rw [hm]
  exact ranges hf _ _ (ht g) (C.parabolics.vertex (U.faceProject ν) a 0) (f a' 0)

theorem value (hu : U.Standard) (hu' : U'.Standard) (hf : (W) = (W')) (ht : T.Heights)
    (χ : LeviClasses (U.y b) → ℂ) (χ' : LeviClasses (U'.y b') → ℂ)
    (hx : ∀ c, χ' (T.classes c) = χ c) :
    U'.family.value b' χ' = U.faceLeviValue h ν hs b χ := by
  let := (U.orbit b).finite
  let := (U'.orbit b').finite
  let := Fintype.ofFinite (LeviClasses (U.y b))
  let := Fintype.ofFinite (LeviClasses (U'.y b'))
  symm
  exact Fintype.sum_equiv T.classes
    (fun c => χ c * (R₀).row.term (U.faceMeasures h ν hs b) c)
    (fun d => χ' d * (X₀).term (U'.measures b') d)
    (fun c => by rw [hx, T.term hu hu' hf ht])

end FaceIso
end Langlands.Endoscopy.Weighted.LocalLieFamily
