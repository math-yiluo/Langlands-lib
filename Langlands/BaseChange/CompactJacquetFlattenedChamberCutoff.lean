import Langlands.BaseChange.CompactJacquetFlattenedChamber
import Langlands.BaseChange.CompactJacquetProductSlopePartition
import Langlands.BaseChange.KappaRefinedConstantTermDeterminantCutoff

/-! # The sum of flattened Jacquet chamber integrals with a determinant cutoff -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  RankinSelberg TraceFormula TwistedVanDijk Unramified
open scoped BigOperators

universe u uV

/-- The part of the flattened regular slope chamber whose embedded coarse Levi point
belongs to the given subset. -/
def compactJacquetCutoffChamber {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    (B : BlockShape n) (S : BlockRefinement B) (U : Set (B.Levi F)) :
    Set ((B.flatten S).Levi F) :=
  (fun m => (flattenedLeviEquivContinuous F B S m).val) ⁻¹' U ∩
    compactJacquetFlattenedChamber B S

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "ρJ" => fun D : BlockShape (n + 1) => LocalFieldData.normalizedJacquet T D ρ
local notation "AJ" => fun D : BlockShape (n + 1) => kappaNormalizedJacquetEnd D hA
local notation "μ" => orbitalDescentLeviHaar F.Carrier
local notation "fJ" => fun D : BlockShape (n + 1) => kappaParabolicConstantTerm F.Carrier D κ hκ
set_option quotPrecheck false in
local notation "detPreimage" => fun (B : BlockShape (n + 1)) (D : Set (Fin B.length → F.Carrierˣ)) =>
  (fun x : B.Levi F.Carrier => fun i => determinant (x i)) ⁻¹' D

/-- A coarse Jacquet twisted trace with a cutoff on the coarse block determinants
is the sum of the flattened Jacquet integrals with the induced chamber cutoffs. -/
def CompactJacquetFlattenedChamberCutoffStatement : Prop :=
  ∀ (hJ : ∀ B, IsAdmissible (ρJ B))
    (Θ : ∀ B : BlockShape (n + 1), B.Levi F.Carrier → ℂ),
    (∀ B, IsTwistedCharacterFunction (ρJ B) (hJ B) (AJ B) (Θ B)) →
    ∀ B : BlockShape (n + 1),
      IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi F.Carrier)) (ρJ B).asModule →
      ∀ (D : Set (Fin B.length → F.Carrierˣ)) (hD : IsClopen (detPreimage B D))
        (f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier)),
        twistedDistribution (μ B) (ρJ B) (hJ B) (AJ B) (SchwartzBruhat.cutoff hD (fJ B f)) =
          ∑' S : BlockRefinement B,
            ∫ m in compactJacquetCutoffChamber B S (detPreimage B D),
              fJ (B.flatten S) f m * Θ (B.flatten S) m ∂μ (B.flatten S)

section SingleChamber

variable {k : ℕ} (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1)

local notation "B" => succBlockShape r hr

variable (S : BlockRefinement (succBlockShape r hr))

local notation "C" => BlockShape.flatten B S

set_option maxHeartbeats 1600000 in
private theorem cutoffChamberIntegral
    (hB : IsAdmissible (ρJ B)) (hC : IsAdmissible (ρJ C))
    (hlen : IsFiniteLength (_root_.MonoidAlgebra ℂ (BlockShape.Levi B F.Carrier)) (ρJ B).asModule)
    (ΘB : BlockShape.Levi B F.Carrier → ℂ) (ΘC : BlockShape.Levi C F.Carrier → ℂ)
    (hΘB : IsTwistedCharacterFunction (ρJ B) hB (AJ B) ΘB)
    (hΘC : IsTwistedCharacterFunction (ρJ C) hC (AJ C) ΘC)
    (D : Set (Fin k → F.Carrierˣ)) (hD : IsClopen (detPreimage B D))
    (f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier)) :
    (∫ x in compactJacquetProductSaturation B S,
      (SchwartzBruhat.cutoff hD (fJ B f)) x * ΘB x ∂μ B) =
      ∫ m in compactJacquetCutoffChamber B S (detPreimage B D), fJ C f m * ΘC m ∂μ C := by
  let H := ∀ i, (S i).Levi F.Carrier
  let e : BlockShape.Levi C F.Carrier ≃ₜ* H := flattenedLeviProductEquivContinuous F.Carrier B S
  let Q : SmoothRep.{0,u,uV} ℂ (BlockShape.Levi B F.Carrier) := SmoothRep.of (ρJ B) hB.1
  let hCov := kappaNormalizedJacquetEnd_covariance B hA (LocalFieldData.leviModulus T B)
  let π := normalizedRefinedJacquetProduct B S Q.representation
  let J := kappaRefinedJacquetEnd B S κ hCov
  have hπ : IsAdmissible π := isAdmissible_normalizedRefinedJacquetProduct B S Q.representation hB
  obtain ⟨E, _, hE⟩ := kappaNormalizedJacquetStages B S κ T hA
  let E' : Representation.Equiv ((ρJ C).comp e.symm.toMonoidHom) π :=
    .mk E.toLinearEquiv fun m => by
      have he := E.isIntertwining' (e.symm m)
      change E.toLinearMap ∘ₗ ρJ C (e.symm m) = π (e (e.symm m)) ∘ₗ E.toLinearMap at he
      rwa [e.apply_symm_apply] at he
  have hE' : E'.toLinearEquiv.conj (AJ C) = J := hE
  have hΞ : IsTwistedCharacterFunction π hπ J (ΘC ∘ e.symm) := by
    let : MeasurableSpace H := borel H
    have : BorelSpace H := ⟨rfl⟩
    intro ξ _
    let := e.symm.isHaarMeasure_map ξ
    obtain ⟨hInt, hTrace⟩ := hΘC.apply_haar (ξ.map e.symm)
    have hcomp := isAdmissible_comp_continuousMulEquiv (ρJ C) e.symm hC
    refine ⟨(locallyIntegrable_map_homeomorph e.symm.toHomeomorph).mp hInt, fun g => ?_⟩
    let g' := Hecke.TestFunction.pullback e.toHomeomorph g
    have hp : MeasurePreserving e.symm ξ (ξ.map e.symm) := ⟨e.symm.continuous.measurable, rfl⟩
    calc
      _ = twistedDistribution ξ ((ρJ C).comp e.symm.toMonoidHom) hcomp (AJ C) g := by
        rw [← hE', twistedDistribution_eq_of_equivalent ξ hcomp hπ E' (AJ C)]
      _ = twistedDistribution (ξ.map e.symm) (ρJ C) hC (AJ C) g' :=
        twistedDistribution_comp_equiv e.symm ξ (ρJ C) hC hcomp (AJ C) g
      _ = ∫ y, g' y * ΘC y ∂ξ.map e.symm := hTrace g'
      _ = _ := by
        have he := hp.integral_comp e.symm.toHomeomorph.measurableEmbedding (fun y => g' y * ΘC y)
        refine he.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
        change g (e (e.symm x)) * ΘC (e.symm x) = g x * ΘC (e.symm x)
        rw [e.apply_symm_apply]
  have hch := compactJacquetLeviChamber F r hr S κ Q hB (AJ B) hCov hκ hlen
    ΘB (ΘC ∘ e.symm) hΘB hΞ (SchwartzBruhat.cutoff hD (fJ B f))
  let Z := compactJacquetProductChamber (F := F.Carrier) B S
  let W := compactJacquetFlattenedChamber (F := F.Carrier) B S
  let P : BlockShape.Levi C F.Carrier → BlockShape.Levi B F.Carrier :=
    fun m => (flattenedLeviEquivContinuous F.Carrier B S m).val
  have hP : Continuous P :=
    continuous_subtype_val.comp (flattenedLeviEquivContinuous F.Carrier B S).continuous
  have hcut : MeasurableSet (P ⁻¹' detPreimage B D) :=
    (hD.preimage hP).isClosed.measurableSet
  let ν := Measure.pi (fun i : Fin k => μ (S i))
  have he : MeasurePreserving e (μ C) ν := flattenedLeviChamberHaar F.Carrier B S
  have heZ : MeasurePreserving e ((μ C).restrict W) (ν.restrict Z) :=
    he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding _
  change _ = ∫ m in P ⁻¹' detPreimage B D ∩ W, fJ C f m * ΘC m ∂μ C
  rw [← Measure.restrict_restrict hcut, ← integral_indicator hcut]
  refine hch.trans ((heZ.integral_comp e.toHomeomorph.measurableEmbedding _).symm.trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  change kappaRefinedConstantTerm F.Carrier B S κ (SchwartzBruhat.cutoff hD (fJ B f)) (e m) *
      ΘC (e.symm (e m)) = (P ⁻¹' detPreimage B D).indicator (fun x => fJ C f x * ΘC x) m
  rw [e.symm_apply_apply, kappaRefinedConstantTermDeterminantCutoff B S κ D hD]
  let d : Fin k → F.Carrierˣ := fun i => determinant ((S i).leviEmbedding F.Carrier (e m i))
  have hm : m ∈ P ⁻¹' detPreimage B D ↔ d ∈ D := Iff.rfl
  change D.indicator (fun _ => kappaRefinedConstantTerm F.Carrier B S κ (fJ B f) (e m)) d *
      ΘC m = _
  by_cases hd : d ∈ D
  · rw [Set.indicator_of_mem hd, Set.indicator_of_mem (hm.mpr hd)]
    exact congrArg (· * ΘC m) (kappaConstantTermStages F.Carrier B S κ hκ f m).symm
  · rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem (fun hx => hd (hm.mp hx)), zero_mul]

end SingleChamber

set_option maxHeartbeats 1600000 in
theorem compactJacquetFlattenedChamberCutoff :
    CompactJacquetFlattenedChamberCutoffStatement F ρ κ hκ A hA := by
  intro hJ Θ hΘ B hlen D hD f
  have hB : ∃ (k : ℕ) (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1),
      succBlockShape r hr = B := by
    let r (i : Fin B.length) := B.size i - 1
    have hrSize (i : Fin B.length) : r i + 1 = B.size i := Nat.sub_add_cancel (B.positive i)
    have hr : ∑ i, (r i + 1) = n + 1 := by simp only [hrSize, B.sum_eq]
    exact ⟨B.length, r, hr, BlockShape.ext_of_size rfl hrSize⟩
  obtain ⟨k, r, hr, rfl⟩ := hB
  let B := succBlockShape r hr
  let _ : (μ B).IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure F.Carrier B
  let U (S : BlockRefinement B) := compactJacquetProductSaturation (F := F.Carrier) B S
  let g := SchwartzBruhat.cutoff hD (fJ B f)
  let φ (x : B.Levi F.Carrier) := g x * Θ B x
  have hφ : Integrable φ (μ B) := by
    simpa only [φ, smul_eq_mul] using
      ((hΘ B).apply_haar (μ B)).1.integrable_smul_left_of_hasCompactSupport
        (𝕜 := ℂ) g.continuous g.hasCompactSupport
  have hsum : μ B = Measure.sum (fun S : BlockRefinement B => (μ B).restrict (U S)) := by
    rw [orbitalDescentLeviHaar_eq_pi_sphericalHaar F hr]
    exact compactJacquetProductSlopePartition B (fun i => sphericalHaar F (r i))
  calc
    _ = ∫ x, φ x ∂μ B := ((hΘ B).apply_haar (μ B)).2 g
    _ = ∑' S : BlockRefinement B, ∫ x in U S, φ x ∂μ B := by
      have he := integral_sum_measure (hsum ▸ hφ)
      rwa [← hsum] at he
    _ = _ := tsum_congr fun S => cutoffChamberIntegral F ρ κ hκ A hA r hr S
      (hJ B) (hJ (B.flatten S)) hlen (Θ B) (Θ (B.flatten S)) (hΘ B) (hΘ (B.flatten S)) D hD f

end Langlands.BaseChange
