import Langlands.BaseChange.Unitary.SimilitudeRelativeProducts
import Langlands.BaseChange.Unitary.ElementaryOrbitMatching

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Centralizer transports for products of relative extensions -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange.Unitary.RelativeProduct

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {I : Type*} [Fintype I] [DecidableEq I] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, ValuativeRel (F i)] [∀ i, IsNonarchimedeanLocalField (F i)] {n : ℕ} [NeZero n]
    (D : ∀ i, UnramifiedSimilitudeDatum (F i) n)
attribute [local instance] scF scL haarF haarL rightF rightL

open ChartOrbitalFamily

variable {D} {γ : P₀ D} {hγ : ∀ i, (D i).base.IsRegularSemisimple (γ i)}
    {μ : ∀ i, Measure ((D i).base.centralizer (γ i))}
    (r : ∀ i, (D i).StableFamilies (hγ i) (μ i))

/-- Read the ordinary reference centralizer in coordinates. -/
def coordinates (γ : P₀ D) : twistedCentralizer (MonoidHom.id (P₀ D)) γ ≃ₜ*
    ∀ i, (D i).base.centralizer (γ i) :=
  piSubgroupEquiv (fun i => (D i).base.centralizer (γ i)) _ fun x => by
    rw [mem_twistedCentralizer]
    simp only [Subgroup.mem_centralizer_singleton_iff, MonoidHom.id_apply]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, funext_iff]
    simp only [Pi.mul_apply]
    exact forall_congr' fun i => eq_comm

local instance scC (i : I) (x : (D i).base.G) : SecondCountableTopology ((D i).base.centralizer x) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

local instance scRef : SecondCountableTopology (twistedCentralizer (MonoidHom.id (P₀ D)) γ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def reference (μ : ∀ i, Measure ((D i).base.centralizer (γ i))) :=
  (Measure.pi μ).map (coordinates γ).symm

omit [DecidableEq I] in
theorem reference_haar [∀ i, (μ i).IsHaarMeasure] : (reference μ).IsHaarMeasure := by
  let : ∀ i, SecondCountableTopology ((D i).base.centralizer (γ i)) := fun i =>
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, LocallyCompactSpace ((D i).base.centralizer (γ i)) := fun i =>
    ((D i).base.isClosed_centralizer (γ i)).locallyCompactSpace
  exact (coordinates γ).symm.isHaarMeasure_map (Measure.pi μ)

def localF (x : ordinaryFibre D γ) (i : I) : (D i).base.centralizer (γ i) ≃ₜ*
    twistedCentralizer (MonoidHom.id (D i).base.G) (x.val i) :=
  let y := (r i).hF ⟨x.val i, x.property i⟩
  ((D i).base.centralizerConj (hγ i) y.val y.property (x.property i).1).trans
    (centralizerIdEquiv (D i).base (x.val i))

def localL (δ : twistedFibre D γ) (i : I) : (D i).base.centralizer (γ i) ≃ₜ*
    twistedCentralizer (D i).action.toMonoidHom (δ.val i) :=
  let y := (r i).hL ⟨δ.val i, δ.property i⟩
  (D i).twistedCentralizerConj (hγ i) y.val y.property (δ.property i).1

def transportF (x : ordinaryFibre D γ) : twistedCentralizer (MonoidHom.id (P₀ D)) γ ≃ₜ*
    twistedCentralizer (MonoidHom.id (P₀ D)) x.val :=
  (coordinates γ).trans (productTransport (fun _ _ => rfl) x.val (localF r x))

def transportL (δ : twistedFibre D γ) : twistedCentralizer (MonoidHom.id (P₀ D)) γ ≃ₜ*
    twistedCentralizer (action D).toMonoidHom δ.val :=
  (coordinates γ).trans (productTransport (fun _ _ => rfl) δ.val (localL r δ))

omit [Fintype I] [DecidableEq I] in
theorem transportF_multiplier (x : ordinaryFibre D γ) (t) :
    ν₀ D (transportF r x t).val = ν₀ D t.val := by
  funext i
  change (D i).base.multiplier (localF r x i (coordinates γ t i)).val = _
  unfold localF
  rw [ContinuousMulEquiv.trans_apply, SimilitudeModel.val_centralizerIdEquiv]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem transportF_matrix (x : ordinaryFibre D γ) (t) (i : I) :
    (D i).base.matrixUnit ((transportF r x t).val i) =
      MulAut.conj ((r i).hF ⟨x.val i, x.property i⟩).val ((D i).base.matrixUnit (t.val i)) := by
  change (D i).base.matrixUnit (localF r x i (coordinates γ t i)).val = _
  unfold localF
  rw [ContinuousMulEquiv.trans_apply, SimilitudeModel.val_centralizerIdEquiv]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem transportL_multiplier (δ : twistedFibre D γ) (t) (i : I) :
    νₑ D (transportL r δ t).val i = Units.map (algebraMap (F i) (D i).extension.L).toMonoidHom
      (ν₀ D t.val i) := rfl

omit [Fintype I] [DecidableEq I] in
theorem transportL_matrix (δ : twistedFibre D γ) (t) (i : I) :
    (D i).upper.matrixUnit ((transportL r δ t).val i) =
      MulAut.conj ((r i).hL ⟨δ.val i, δ.property i⟩).val
        ((D i).ambientExtend ((D i).base.matrixUnit (t.val i))) := rfl

variable [∀ i, (μ i).IsHaarMeasure]

theorem transportF_preserving (x : ordinaryFibre D γ) :
    MeasurePreserving (transportF r x) (reference μ) ((ordinary r).measures.centralizer x) := by
  refine ⟨(transportF r x).continuous.measurable, ?_⟩
  unfold reference
  rw [Measure.map_map (g := transportF r x) (f := (coordinates γ).symm)
    (transportF r x).continuous.measurable (coordinates γ).symm.continuous.measurable]
  have he : transportF r x ∘ (coordinates γ).symm = ⇑(productTransport (τ := MonoidHom.id (P₀ D))
      (fun _ _ => rfl) x.val (localF r x)) := by
    funext t
    simp only [Function.comp_apply, transportF, ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.apply_symm_apply]
  rw [he]
  let : ∀ i, SecondCountableTopology ((D i).base.centralizer (γ i)) := fun i =>
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, LocallyCompactSpace ((D i).base.centralizer (γ i)) := fun i =>
    ((D i).base.isClosed_centralizer (γ i)).locallyCompactSpace
  exact (productTransport_preserving (τ := MonoidHom.id (P₀ D)) (fun _ _ => rfl) x.val (localF r x)
    (fun _ => continuous_id) μ (fun i => (r i).ordinary.measures.centralizer ⟨x.val i, x.property i⟩)
    (fun i => (r i).ordinary.measures.haar _) (fun i => (r i).transportF _) _
    (product_map (τ := MonoidHom.id (P₀ D)) (Y := ordinaryFibre D γ) (fun _ _ => rfl)
      (fun _ => Iff.rfl) (fun _ => continuous_id) (fun i => (r i).ordinary) x)).map_eq

theorem transportL_preserving (δ : twistedFibre D γ) :
    MeasurePreserving (transportL r δ) (reference μ) ((twisted r).measures.centralizer δ) := by
  refine ⟨(transportL r δ).continuous.measurable, ?_⟩
  unfold reference
  rw [Measure.map_map (g := transportL r δ) (f := (coordinates γ).symm)
    (transportL r δ).continuous.measurable (coordinates γ).symm.continuous.measurable]
  have he : transportL r δ ∘ (coordinates γ).symm = ⇑(productTransport (τ := (action D).toMonoidHom)
      (fun _ _ => rfl) δ.val (localL r δ)) := by
    funext t
    simp only [Function.comp_apply, transportL, ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.apply_symm_apply]
  rw [he]
  let : ∀ i, SecondCountableTopology ((D i).base.centralizer (γ i)) := fun i =>
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, LocallyCompactSpace ((D i).base.centralizer (γ i)) := fun i =>
    ((D i).base.isClosed_centralizer (γ i)).locallyCompactSpace
  exact (productTransport_preserving (τ := (action D).toMonoidHom) (fun _ _ => rfl) δ.val (localL r δ)
    (fun i => (D i).continuous_action) μ (fun i => (r i).twisted.measures.centralizer ⟨δ.val i, δ.property i⟩)
    (fun i => (r i).twisted.measures.haar _) (fun i => (r i).transportL _) _
    (product_map (τ := (action D).toMonoidHom) (Y := twistedFibre D γ) (fun _ _ => rfl)
      (fun _ => Iff.rfl) (fun i => (D i).continuous_action) (fun i => (r i).twisted) δ)).map_eq

end Langlands.BaseChange.Unitary.RelativeProduct
