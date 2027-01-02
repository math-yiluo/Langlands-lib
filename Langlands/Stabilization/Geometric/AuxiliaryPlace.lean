import Langlands.Stabilization.Geometric.AuxiliaryComponent
import Langlands.Stabilization.Geometric.AuxiliaryProductRows

/-! # Local auxiliary representatives for the measured product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical

universe w t
namespace Langlands.Stabilization.Geometric
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted TraceFormula.Ordinary AuxiliaryHeight LocalLeviTests GeometricTests
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Component.pointTopology RationalTest.component_affine
  RationalTest.component_finiteType RationalTest.component_group RationalTest.component_hausdorff
  RationalTest.component_locallyCompact RationalTest.component_disconnected twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F] {M : GlobalKGroup F} {W : GlobalCentralTorus M}
    {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}
    (v : FinitePlace F) (i : M.Index)

private local instance : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField
private local instance : IsTopologicalRing (AtPlace F (.inr v)) :=
  inferInstanceAs (IsTopologicalRing (FiniteCompletion F v))
private local instance : T2Space (AtPlace F (.inr v)) :=
  Langlands.BruhatTits.localField_t2Space (AtPlace F (.inr v))

/-- Projection from the intrinsic height of a local component to the
quotient of the global height space by the central directions. -/
def GlobalCentralTorus.factorProjection (W : GlobalCentralTorus M) (v : FinitePlace F)
    (i : M.Index) : RealCharacterDual (AtPlace F (.inr v))
      ((M.localGroup (.inr v)).component ((M.localization (.inr v)).index i)).G →ₗ[ℝ]
      (RealCharacterDual F (M.component i).G ⧸ W.centralDirections i) :=
  (projectedDual (algebraBaseMap F (FiniteCompletion F v)) (W.quotientHeight i)).comp
    (heightEquiv ((M.localization (.inr v)).component i).iso.symm).toLinearMap

theorem GlobalCentralTorus.factorProjection_height (W : GlobalCentralTorus M) (v : FinitePlace F)
    (i : M.Index) (x : M.factorPoints i (.inr v)) :
    W.factorProjection v i
      (((M.localGroup (.inr v)).component ((M.localization (.inr v)).index i)).padicChart.height x) =
      W.quotientHeight i (M.localHeight i (.inr v) x).toAdd := by
  rw [M.localHeight_eq_finiteHeight v i]
  exact congrArg (projectedDual (algebraBaseMap F (FiniteCompletion F v)) (W.quotientHeight i))
    (M.factorHeight_eq i v x)

namespace LeviMeasuredPlaces
variable (D : LeviMeasuredPlaces.{0,w} ζ K) (hv : Sum.inr v ∈ V)
    {Y : (M.localGroup (.inr v)).Index → StableSpace (AtPlace F (.inr v))} {Z : ∀ j, FullCentre (Y j)}
    (a : ∀ j, ComponentComparison ((M.localGroup (.inr v)).component j) (centralImage W (.inr v) j)
      (imageCharacter D.unitary (.inr v) j) (Z j))

/-- A test assembled from one full central test per local component. -/
def auxiliaryLocal
    (a : ∀ j, ComponentComparison ((M.localGroup (.inr v)).component j) (centralImage W (.inr v) j)
      (imageCharacter D.unitary (.inr v) j) (Z j)) :
    (∀ j, (Z j).tests (fullValuation (Y j))) →ₗ[ℂ] (D.places.tests (⟨.inr v, hv⟩ : V)).Test where
  toFun f j := (a j).pull (f j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
    (p : ∀ j, RealCharacterDual (AtPlace F (.inr v)) (Y j).H →ₗ[ℝ] A)
    (h : ∀ i, LinearMap.ker (W.factorProjection v i) ≤
      LinearMap.ker ((p ((M.localization (.inr v)).index i)).comp
        (a ((M.localization (.inr v)).index i)).downstairs))
    (f : ∀ j, (Z j).tests (fullValuation (Y j)))
    (hf : ∀ j, (f j).val.val ∈ heightSupport (Z j).lifts
      (fun x => p j (padicHeight (Y j).H ((Y j).E.project x))))

include h hf in
theorem auxiliaryLocal_projected :
    D.places.embed (⟨.inr v, hv⟩ : V) (D.auxiliaryLocal v hv a f) ∈ projectedAt W (⟨.inr v, hv⟩ : V) := by
  apply mem_projectedAt.mpr
  intro i
  have := finiteDimensional_height (M.component i).reductive
  have := (W.centralDirections i).closed_of_finiteDimensional
  have hx := (a ((M.localization (.inr v)).index i)).pull_support
    (p ((M.localization (.inr v)).index i)) (W.factorProjection v i)
    (h i) (f ((M.localization (.inr v)).index i)) (hf ((M.localization (.inr v)).index i))
  simp_rw [W.factorProjection_height v i] at hx
  exact hx

variable {I : V → Type t} (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ)

include h hf in
/-- The support of a row class can be verified on full auxiliary tests
using only their row values and the height comparison. -/
theorem rowSupported_of_auxiliary (x : (D.localRows d (⟨.inr v, hv⟩ : V)).Q)
    (hx : ∀ r, (D.localRows d (⟨.inr v, hv⟩ : V)).orbital r (D.auxiliaryLocal v hv a f) =
      regularValues (D.localRows d (⟨.inr v, hv⟩ : V)) x r) : D.rowSupported d (⟨.inr v, hv⟩ : V) x := by
  refine ⟨D.auxiliaryLocal v hv a f, D.auxiliaryLocal_projected v hv a p h f hf, ?_⟩
  exact regularValues_injective _ (funext hx)

end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
