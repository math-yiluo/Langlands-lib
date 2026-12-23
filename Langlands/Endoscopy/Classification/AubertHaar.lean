import Langlands.Endoscopy.Classification.AubertSource
import Langlands.Endoscopy.Classification.AubertUnitary

/-! # Haar normalization from the GL comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open PrincipalCuts SimultaneousTransfer Langlands.GroupScheme
open scoped PointInstances
universe u v w i g r o a b d l k

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)
    {F : Type l} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A rational model in the matrix coordinates of the GL complex, before choosing measures. -/
structure SchemeModel (α : G ≅ G) where
  group : InvolutiveGroup α
  matrix : letI := H.topology; rationalPoints G ≃ₜ* Langlands.GeneralLinear x.G.degree E.Carrier
  twist : ∀ z, matrix (rationalPoints.mapEquiv α z) = Y.X.θ (matrix z)

namespace SchemeModel
variable {Y} {α : G ≅ G} (Z : Y.SchemeModel α)

def target : rationalPoints G ≃ₜ* (D.gl x).glGroup.X :=
  letI := H.topology
  Z.matrix.trans Y.target

def old : rationalPoints G ≃ₜ* (D.gl s.original).glGroup.X :=
  letI := H.topology
  Z.matrix.trans Y.source

/-- Pull the Haar measure of the new key back to the rational group. -/
def dg : Measure (rationalPoints G) := (D.gl x).glGroup.haar.map Z.target.symm

instance haar : Z.dg.IsHaarMeasure := Z.target.symm.isHaarMeasure_map _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
theorem map_target : Z.dg.map Z.target = (D.gl x).glGroup.haar := by
  rw [dg, Measure.map_map (show Measurable Z.target from Z.target.continuous.measurable)
    (show Measurable Z.target.symm from Z.target.symm.continuous.measurable)]
  have h : Z.target ∘ Z.target.symm = id := funext Z.target.apply_symm_apply
  rw [h, Measure.map_id]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
theorem map_old : Z.dg.map Z.old = (D.gl x).glGroup.haar.map Y.transport.changeGL := by
  rw [dg, Measure.map_map (show Measurable Z.old from Z.old.continuous.measurable)
    (show Measurable Z.target.symm from Z.target.symm.continuous.measurable)]
  congr 1
  funext y
  obtain ⟨z, rfl⟩ := Z.target.surjective y
  rw [Function.comp_apply, Z.target.symm_apply_apply]
  let := H.topology
  exact (congrArg Y.source (Y.target.symm_apply_apply (Z.matrix z))).symm

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- The same rational measure gives both Haar measures exactly when transport preserves Haar. -/
theorem map_old_iff : Z.dg.map Z.old = (D.gl s.original).glGroup.haar ↔ Y.transport.SameHaar := by
  rw [Z.map_old]
  rfl

def source (m : OrbitalMeasures α Z.dg) : Source α := Z.group.source m

theorem source_trivial (m : OrbitalMeasures α Z.dg) : (Z.source m).ω = 1 := rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
private theorem volume {L : Type k} [TopologicalSpace L] [Group L] [T2Space L]
    [MeasurableSpace L] [BorelSpace L] (e : rationalPoints G ≃ₜ* L)
    (ν : Measure L) (h : Z.dg.map e = ν) (Ω : TopologicalSpace.PositiveCompacts (rationalPoints G)) :
    Z.dg Ω = ν (e '' (Ω : Set _)) := by
  rw [← h, Measure.map_apply (show Measurable e from e.continuous.measurable)
    (show MeasurableSet (e '' (Ω : Set _)) from (Ω.isCompact.image e.continuous).measurableSet),
    Set.preimage_image_eq _ e.injective]

variable [CharZero F] [IsAffineHom G.X.hom]

/-- Both volume conditions follow from the common GL normalization. -/
def coordinates (m : OrbitalMeasures α Z.dg) (h : Y.transport.SameHaar) :
    Y.Coordinates (Z.source m) := by
  let Ω := Classical.choice (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts (rationalPoints G)))
  exact ⟨Z.matrix, Z.twist, Ω, Z.volume Z.target _ Z.map_target Ω,
    Z.volume Z.old _ (Z.map_old_iff.mpr h) Ω⟩

end SchemeModel

/-- The split model covers the pinned inverse transpose. -/
def splitModel (h : Y.Split) :
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    Y.SchemeModel (SplitGL.pinned x.G.degree E.Carrier) := by
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  exact ⟨SplitGL.group _ _, SplitGL.matrix _ _, fun y =>
    (SplitGL.matrix_twist x.G.degree E.Carrier y).trans (h _).symm⟩

set_option maxRecDepth 2500 in
/-- The restricted model covers the pinned inverse transpose with coefficient involution. -/
def unitaryModel {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F E.Carrier] [Module.Finite F E.Carrier]
    {σ : E.Carrier ≃ₐ[F] E.Carrier} {hσ : σ * σ = 1} (h : Y.Unitary σ hσ) :
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    ∀ [IsModuleTopology F E.Carrier], Y.SchemeModel (RestrictedGL.pinned x.G.degree σ hσ) := by
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  intro _
  exact ⟨RestrictedGL.group _ σ hσ, RestrictedGL.matrix _ F _, fun y =>
    (RestrictedGL.matrix_twist x.G.degree σ hσ y).trans (h _).symm⟩

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
