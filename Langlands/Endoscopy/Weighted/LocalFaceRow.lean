import Langlands.Endoscopy.Weighted.LocalFaceCell
import Langlands.Endoscopy.Weighted.CoverMeasures
import Langlands.GroupScheme.IntegralModel.LocalReductivity

/-! # The weighted Lie row of a rational face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (M : IntegralModel ↥𝒪[F] F G)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

/-- Pull back the ambient compact open subgroup along the cell Levi inclusion. -/
def cellUnit : _root_.TopologicalSpace.PositiveCompacts (rationalPoints (M.cellLevi χ)) := by
  let U := CentralizerArrangement.unitOn M (M.cellLeviHom χ) (M.cellLeviHom_closed χ)
  exact { carrier := U.K
          isCompact' := U.isCompact
          interior_nonempty' := by rw [U.isOpen.interior_eq]; exact ⟨1, U.K.one_mem⟩ }

variable {M χ}

/-- The Lie centralizer is already in the face Levi. -/
theorem ToralCell.lie_le {x : Space (M.cellLevi χ)} (A : ToralCell M χ x)
    (z : Space G) (hz : ⁅leviLie M χ x, z⁆ = 0) :
    z ∈ LinearMap.range (Lie.targetMapLinear (M.cellLeviHom χ) F) := by
  obtain ⟨T, j, _, hr⟩ := A.toral
  have hi : (torusCentralizer (M.genericCocharacter χ)).IsRepresentedBy (M.cellLeviHom χ) := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer]
    exact M.isRepresentedBy_cellLeviHom χ
  have h := toralCentralizer_le hi (LinearMap.mem_range_self _ x) hr
  have : Smooth G.X.hom := A.group.smooth
  rw [← SubgroupFunctor.lie_eq_range _ F _ hi, ← hi.2] -- identify the range in the group
  exact h _ (Lie.mem_elementCentralizerLie_of_lie_eq_zero G _ z hz)

/-- The ambient stabilizer measures induce quotient measures for the whole row. -/
theorem CellRow.toral_measures (B : CellRow.{u,i,j,k} M χ) (hG : IsConnectedReductive G)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (ht : ∀ c, ToralCell M χ (B.point c)) (m : ∀ c, OrbitMeasure (groupHaar M) (B.T c)) :
    ∃ n : B.row.Measures, ∀ c, Nonempty (B.Comparison c n (m c).ν) :=
  B.exists_comparison hG (M.isReductive_of_reductive_localField hG hs)
    (fun c => (ht c).regular) (fun c => (ht c).lie_le) (fun c => (ht c).stabilizer_eq) m

end RationalLie

namespace LocalLieFamily

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S) (c : LeviClasses (U.y b))

local notation "λ₀" => C.modelVector h ν
local notation "L₀" => C.B.cellLevi (λ₀)
local notation "ι₀" => rationalPoints.map (C.B.cellLeviHom (λ₀))
local notation "V₀" => relativeFlat e ρ S (InvariantCut.Direction.zeros (C.direction ν))
local notation "H₀" => stabilizer (rationalPoints (L₀)) (U.facePoint h ν hs b c)

/-- Project lifted heights to the relative space of the face Levi. -/
def faceProject : (rationalCharacters C.M →+ ℝ) →ₗ[ℝ] (V₀) :=
  (V₀).orthogonalProjectionOnto.toLinearMap.comp
    ((fixedFlat e ρ S).subtype.comp (LeviHeight.lift C.P C.L ρ e U.height).toLinearMap)

/-- Translate by the negative of the projected vertex at chart zero and then
restrict to the refining charts. This makes each vertex invariant on the left. -/
def faceVertices : LeftQuotient (H₀) → C.refinements ν → (V₀) :=
  descend (H₀) (fun m (a : C.refinements ν) => C.parabolics.vertex (U.faceProject ν) ((ι₀) m) a.val -
      C.parabolics.vertex (U.faceProject ν) ((ι₀) m) 0) (by
    intro t m
    have ht := (U.facePoint_cell h ν hs b c).stabilizer_eq.le
      (show (ι₀) t.val ∈ (H₀).map (ι₀) from ⟨_, t.property, rfl⟩)
    rw [U.facePoint_image] at ht
    obtain ⟨l, hl⟩ := (U.orbit b).inside c ht
    funext a
    rw [map_mul, ← hl, LocalParabolics.vertex_mul, LocalParabolics.vertex_mul,
      add_sub_add_left_eq_sub])

/-- The Levi class sum uses the pulled-back group and Lie units, keeping the
original representatives, with the normalized vertices on the Levi quotient. -/
def faceRow : CellRow.{u,0,w,u} C.B (λ₀) := by
  letI := rationalPoint_locallyCompactSpace F (L₀)
  letI : MeasurableSpace (V₀) := borel _
  letI : BorelSpace (V₀) := ⟨rfl⟩
  letI := (U.orbit b).finite
  exact {
    dl := Measure.haarMeasure (cellUnit C.B (λ₀))
    mass := Measure.haarMeasure_self (K₀ := cellUnit C.B (λ₀))
    C := LeviClasses (U.y b)
    point := U.facePoint h ν hs b
    closed c := (stabilizerStatement (L₀) _).1
    I := C.refinements ν
    V := (V₀)
    dv := volume
    Y := U.faceVertices h ν hs b
    right := by
      intro c l m hm a
      simp only [faceVertices, descend_mk, LocalParabolics.vertex, map_mul,
        LocalParabolic.height_mul_of_mem_integralPoints _ _ hm] }

local notation "R₀" => U.faceRow h ν hs b

theorem faceRow_weight (m : rationalPoints (L₀)) :
    arthurWeight (R₀).dv ((R₀).Y c (Quotient.mk _ m)) = U.faceWeight ν ((ι₀) m) := by
  letI : MeasurableSpace (V₀) := borel _
  letI : BorelSpace (V₀) := ⟨rfl⟩
  let X := C.parabolics.vertex (U.faceProject ν) ((ι₀) m)
  change arthurWeight volume (fun a : C.refinements ν => X a.val - X 0) =
    arthurWeight volume (fun a : C.refinements ν => X a.val)
  simp only [sub_eq_neg_add]
  exact arthurWeight_add_const volume (-(X 0)) (fun a : C.refinements ν => X a.val)

/-- The ambient stabilizer measure and quotient for one original class. -/
def ambientMeasure : OrbitMeasure (groupHaar C.B)
    (stabilizer (rationalPoints C.G) (GeometricLie.point (SeparableClosure F) C.M C.i
      (U.y b) (U.orbit b).A c)) where
  closed := (U.orbit b).closed c
  dh := (U.measures b).dt c
  haar := (U.measures b).haar c
  rightInv := (U.measures b).right c
  ν := (U.measures b).ν c
  compat := (U.measures b).compatible c

theorem exists_faceMeasures : ∃ m : (R₀).row.Measures, ∀ c, Nonempty
    ((R₀).Comparison c m (measureAt (U.facePoint_image h ν hs b c) ((U.measures b).ν c))) := by
  obtain ⟨m, hm⟩ := (R₀).toral_measures C.redG C.special (U.facePoint_cell h ν hs b)
    (fun c => orbitAt (U.facePoint_image h ν hs b c) (U.ambientMeasure b c))
  refine ⟨m, fun c => ?_⟩
  have hc := hm c
  rw [orbitAt_quotient] at hc
  exact hc

/-- Quotient measures obtained by descent from the original class measures. -/
def faceMeasures : (R₀).row.Measures := (U.exists_faceMeasures h ν hs b).choose

end LocalLieFamily
end Langlands.Endoscopy.Weighted
