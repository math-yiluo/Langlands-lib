import Langlands.Endoscopy.GlobalPacket.Exhaustion.SmoothFactors
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceAction
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketProjection
import Langlands.GroupScheme.AffinePointTotallyDisconnected

/-! # Adelic packet actions from local representation models -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet
universe v p r w
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

/-- An actual smooth model, before completion. -/
structure SmoothModel (G : Type) [Group G] [TopologicalSpace G] where
  V : Type w
  [add : AddCommGroup V]
  [module : Module ℂ V]
  [nontrivial : Nontrivial V]
  ρ : Representation ℂ G V
  admissible : IsAdmissible ρ
  unitary : IsUnitarizable ρ

attribute [instance] SmoothModel.add SmoothModel.module SmoothModel.nontrivial

/-- A representation at each occurrence. The finite-place hypotheses refer
only to smooth fixed spaces. -/
structure LocalModels {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    (S₀ : Finset (FinitePlace F)) {I : Place F → Type r} (U : ∀ i, Set (I i)) where
  arch : ∀ i : NumberField.InfinitePlace F, I (.inl i) → LocalAction.{w} (PlaceGroupPoints F X.G (.inl i))
  admissible : ∀ i a, Langlands.Archimedean.IsAdmissible (arch i a).ρ (sliceCompact X i)
  fin : ∀ p : FinitePlace F, I (.inr p) → SmoothModel.{w} (PlaceGroupPoints F X.G (.inr p))
  line : ∀ p ∉ S₀, ∀ a ∈ U (.inr p),
    Module.finrank ℂ (fixedVectors (fin p a).ρ (X.U.K p).toSubgroup) = 1
  zero : ∀ p ∉ S₀, ∀ a ∉ U (.inr p), fixedVectors (fin p a).ρ (X.U.K p).toSubgroup = ⊥

/-- Realize the given models on Hilbert spaces, preserving the original
archimedean actions and the finite-place distributions with the chosen measures. -/
def LocalModels.Completes {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {S₀ : Finset (FinitePlace F)} {I : Place F → Type r} {U : ∀ i, Set (I i)}
    (L : LocalModels.{r,w} X S₀ U) (P : AdmissibleFactors.{r,w} X S₀ U) : Prop :=
  (∀ i a, P.R (.inl i) a = L.arch i a) ∧
  ∀ p a, let R := P.R (.inr p) a
         let M := L.fin p a
         ∃ j : M.V →ₗ[ℂ] R.H, Function.Injective j ∧ DenseRange j ∧
           (∀ g x, j (M.ρ g x) = R.ρ g (j x)) ∧
           (∀ W : OpenSubgroup _, R.fixed W.toSubgroup = (fixedVectors M.ρ W.toSubgroup).map j) ∧
           ∀ (m : Measure (PlaceGroupPoints F X.G (.inr p))) [m.IsHaarMeasure] (f : SchwartzBruhat _),
             operatorTrace (R.act m f) = Character.distribution m M.ρ M.admissible f

/-- Produce local factors and the actions on the full symmetric module before
imposing any component character or copy count. -/
def AdelicModelsStatement : Prop :=
  SmoothFactorsStatement.{w} → SliceActionStatement.{r,w} → RestrictedHilbertStatement.{w} →
  PacketActionStatement.{w,0,0} → PureFactorsStatement.{w} → UniformRangeStatement.{w,0} →
  SliceFactorsStatement → SliceOperatorsStatement.{r,w} → LocalActionStatement.{w} →
  LocalRangeStatement.{w} → SliceBoundsStatement → SliceTraceStatement.{r} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X),
    HeckeData.Covers X.U.K →
  ∀ {B : Place F → Type v} [∀ v, AddCommGroup (B v)] {Irr : Place F → Type p}
    {C : ∀ v, PairedPacket.{p,v,r} (Irr v) (B v)} {U : ∀ i, Set (C i).Occ}
    {S₀ : Finset (FinitePlace F)} (L : LocalModels.{r,w} X S₀ U),
    ∃ P : AdmissibleFactors.{r,w} X S₀ U, L.Completes P ∧
      ∀ (σ : Symmetries F X.G) (T : SliceFamily X σ S₀),
        ∃ π : RestrictedOccurrences (P := C) U → TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ),
          ∀ i, P.Realizes i.val.occ T (π i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
