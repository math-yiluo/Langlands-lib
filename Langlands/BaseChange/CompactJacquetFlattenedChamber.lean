import Langlands.BaseChange.CompactJacquetLeviChamber
import Langlands.BaseChange.FlattenedLeviChamberHaar

/-! # The refined slope chamber integral on the flattened Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  RankinSelberg TraceFormula TwistedVanDijk Unramified
open scoped BigOperators

universe u uV

private theorem transportedCharacterFunction
    {L H : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : H ≃ₜ* L) {ρ : Representation ℂ L V} {π : Representation ℂ H W}
    (hρ : IsAdmissible ρ) (hπ : IsAdmissible π)
    {A : Module.End ℂ V} {D : Module.End ℂ W} {Θ : L → ℂ}
    (E : Representation.Equiv (ρ.comp d.toMonoidHom) π) (hE : E.toLinearEquiv.conj A = D)
    (hΘ : IsTwistedCharacterFunction ρ hρ A Θ) :
    IsTwistedCharacterFunction π hπ D (Θ ∘ d) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  intro μ _
  let := d.isHaarMeasure_map μ
  have hcomp := isAdmissible_comp_continuousMulEquiv ρ d hρ
  obtain ⟨hInt, hTrace⟩ := hΘ.apply_haar (μ.map d)
  refine ⟨(locallyIntegrable_map_homeomorph d.toHomeomorph).mp hInt, fun f => ?_⟩
  let f' := Hecke.TestFunction.pullback d.symm.toHomeomorph f
  have hp : MeasurePreserving d μ (μ.map d) := ⟨d.continuous.measurable, rfl⟩
  calc
    twistedDistribution μ π hπ D f =
      twistedDistribution μ (ρ.comp d.toMonoidHom) hcomp A f := by
        rw [← hE, twistedDistribution_eq_of_equivalent μ hcomp hπ E A]
    _ = twistedDistribution (μ.map d) ρ hρ A f' :=
      twistedDistribution_comp_equiv d μ ρ hρ hcomp A f
    _ = ∫ y, f' y * Θ y ∂μ.map d := hTrace f'
    _ = _ := by
      have h := hp.integral_comp d.toHomeomorph.measurableEmbedding (fun y => f' y * Θ y)
      refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      change f (d.symm (d x)) * Θ (d x) = f x * Θ (d x)
      rw [d.symm_apply_apply]

/-- In the flattened Levi, each run of blocks belonging to a coarse block
is in its inner regular slope chamber. -/
def compactJacquetFlattenedChamber {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (B : BlockShape n) (S : BlockRefinement B) : Set ((B.flatten S).Levi F) :=
  (flattenedLeviProductEquivContinuous F B S) ⁻¹' compactJacquetProductChamber B S

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {k n : ℕ}
  (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1)

private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "B" => succBlockShape r hr
local notation "T" => LocalFieldData.ofInstances F.Carrier

variable (S : BlockRefinement (succBlockShape r hr)) {V : Type uV}
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "C" => BlockShape.flatten B S
local notation "ρJ" => LocalFieldData.normalizedJacquet T
local notation "AJ" => fun D : BlockShape (n + 1) => kappaNormalizedJacquetEnd D hA
local notation "U" => compactJacquetProductSaturation (F := F.Carrier) B S
local notation "W" => compactJacquetFlattenedChamber (F := F.Carrier) B S

/-- A product slope saturation for a coarse Jacquet character gives a chamber
integral for the flattened Jacquet character and the flattened constant term. -/
def CompactJacquetFlattenedChamberStatement : Prop :=
  ∀ (hB : IsAdmissible (ρJ B ρ)) (hC : IsAdmissible (ρJ C ρ)),
    IsFiniteLength (_root_.MonoidAlgebra ℂ (BlockShape.Levi B F.Carrier)) (ρJ B ρ).asModule →
    ∀ (ΘB : BlockShape.Levi B F.Carrier → ℂ) (ΘC : BlockShape.Levi C F.Carrier → ℂ),
      IsTwistedCharacterFunction (ρJ B ρ) hB (AJ B) ΘB →
      IsTwistedCharacterFunction (ρJ C ρ) hC (AJ C) ΘC →
      ∀ f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier),
        (∫ x in U, kappaParabolicConstantTerm F.Carrier B κ hκ f x * ΘB x
            ∂orbitalDescentLeviHaar F.Carrier B) =
          ∫ m in W, kappaParabolicConstantTerm F.Carrier C κ hκ f m * ΘC m
            ∂orbitalDescentLeviHaar F.Carrier C

set_option maxHeartbeats 1600000 in
theorem compactJacquetFlattenedChamberIntegral :
    CompactJacquetFlattenedChamberStatement F r hr S ρ κ hκ A hA := by
  intro hB hC hlen ΘB ΘC hΘB hΘC f
  let H := ∀ i, (S i).Levi F.Carrier
  let e : BlockShape.Levi C F.Carrier ≃ₜ* H := flattenedLeviProductEquivContinuous F.Carrier B S
  let Q : SmoothRep.{0,u,uV} ℂ (BlockShape.Levi B F.Carrier) := SmoothRep.of (ρJ B ρ) hB.1
  let hCov := kappaNormalizedJacquetEnd_covariance B hA (LocalFieldData.leviModulus T B)
  let π := normalizedRefinedJacquetProduct B S Q.representation
  let D := kappaRefinedJacquetEnd B S κ hCov
  have hπ : IsAdmissible π := isAdmissible_normalizedRefinedJacquetProduct B S Q.representation hB
  obtain ⟨E, _, hE⟩ := kappaNormalizedJacquetStages B S κ T hA
  let E' : Representation.Equiv ((ρJ C ρ).comp e.symm.toMonoidHom) π :=
    .mk E.toLinearEquiv fun m => by
      have he := E.isIntertwining' (e.symm m)
      change E.toLinearMap ∘ₗ ρJ C ρ (e.symm m) =
        π (e (e.symm m)) ∘ₗ E.toLinearMap at he
      rwa [e.apply_symm_apply] at he
  have hΞ : IsTwistedCharacterFunction π hπ D (ΘC ∘ e.symm) :=
    transportedCharacterFunction e.symm hC hπ E' hE hΘC
  have hch := compactJacquetLeviChamber F r hr S κ Q hB (AJ B) hCov hκ hlen
    ΘB (ΘC ∘ e.symm) hΘB hΞ (kappaParabolicConstantTerm F.Carrier B κ hκ f)
  let μ := orbitalDescentLeviHaar F.Carrier C
  let ν := Measure.pi (fun i : Fin k => orbitalDescentLeviHaar F.Carrier (S i))
  let Z := compactJacquetProductChamber (F := F.Carrier) B S
  have he : MeasurePreserving e μ ν := flattenedLeviChamberHaar F.Carrier B S
  have heZ : MeasurePreserving e (μ.restrict W) (ν.restrict Z) :=
    he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding _
  refine hch.trans ((heZ.integral_comp e.toHomeomorph.measurableEmbedding _).symm.trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  change kappaRefinedConstantTerm F.Carrier B S κ
      (kappaParabolicConstantTerm F.Carrier B κ hκ f) (e m) * ΘC (e.symm (e m)) =
    kappaParabolicConstantTerm F.Carrier C κ hκ f m * ΘC m
  rw [e.symm_apply_apply]
  exact congrArg (· * ΘC m) (kappaConstantTermStages F.Carrier B S κ hκ f m).symm

end Langlands.BaseChange
