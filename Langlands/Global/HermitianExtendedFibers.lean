import Langlands.Global.HermitianExtendedCoarea
import Langlands.Global.HermitianExtendedIdentity
import Langlands.Global.HermitianFiniteDisintegration
import Langlands.Global.HermitianExtendedModulation

/-! # Continuous finite orbital densities for extended Hermitian spaces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter _root_.Topology
variable {r : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace F :=
  (planeCoefficientCoordinates (D := D) Af).symm.totallyDisconnectedSpace
local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)

/-- The finite level of a plane vector in trace coordinates. -/
def finitePlaneLevelTuple (x : Xf) : Y := traceLevelTuple θ b Af (planeValueOver θ c Af x)

theorem continuous_finitePlaneLevelTuple : Continuous (finitePlaneLevelTuple θ c b) :=
  (IsModuleTopology.continuous_of_linearMap (traceLevelLinear θ b Af)).comp
    (continuous_planeValueOver θ c Af)

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i)

include hc in
theorem finitePlaneLevelTuple_eq_iff (x : Xf) (i : rationalLevels θ) :
    finitePlaneLevelTuple θ c b x = finiteRationalTuple θ b i ↔ planeValueOver θ c Af x = finiteLevel θ i := by
  constructor
  · intro hx
    rw [← traceLevelLift_of_symmetric θ b Af (planeValueOver_fixed θ c hc Af x)]
    change traceLevelLift θ b Af (finitePlaneLevelTuple θ c b x) = _
    rw [hx]
    exact traceLevelLift_rational θ b Af i
  · intro hx
    rw [finitePlaneLevelTuple, hx]
    exact funext (traceLevelTuple_rational θ b Af i)

/-- Real and finite factors with compatible Haar normalizations and a continuous
family of finite fiber measures extending the given rational fibers. -/
def IsNormalizedPlaneFamily (dx : Measure (ι → A)) (dw : Measure θ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels θ → Measure Xf) : Prop :=
  ∃ (dt : Measure A) (dv : Measure V) (μ : Measure Xf) (ρ : Measure Y) (ξ : Y → Measure Xf),
    dt.IsAddHaarMeasure ∧ dv.IsAddHaarMeasure ∧ μ.IsAddHaarMeasure ∧ ρ.IsAddHaarMeasure ∧
    MeasurePreserving (realPlaneLevelChart θ c b) (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dt.prod dt)) ∧
    (dx.prod (dt.prod dt)).prod μ = planeHaar e ∧
    MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r) ∧
    (∀ y, IsFiniteMeasureOnCompacts (ξ y)) ∧
    HasContinuousFiberDensity (finitePlaneLevelTuple θ c b) μ ρ ξ ∧
    ν = ξ ∘ finiteRationalTuple θ b

variable {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}

include hc in
theorem IsNormalizedPlaneFamily.ae_level (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) : ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i := by
  obtain ⟨_,_,_,_,ξ,_,_,_,_,_,_,_,_,hd,rfl⟩ := h
  exact (hd.1 (finiteRationalTuple θ b i)).mono fun x hx => (finitePlaneLevelTuple_eq_iff θ c b hc x i).mp hx

theorem IsNormalizedPlaneFamily.finite_on_compacts (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) : IsFiniteMeasureOnCompacts (ν i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hf,_,rfl⟩ := h
  exact hf _

variable [Nonempty ι] (hu : ∀ i, IsUnit (c i)) (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hc hu hθ hd in
/-- Continuous finite disintegration from compact open tests and a separated
neighborhood in the adelic level quotient. -/
theorem exists_finitePlaneDensity {dz : Measure X} [dz.IsAddHaarMeasure]
    {dv : Measure V} [dv.IsAddHaarMeasure] {μ : Measure Xf} [μ.IsAddHaarMeasure]
    {ρ : Measure Y} [ρ.IsAddHaarMeasure] (hz : dz.prod μ = planeHaar e)
    (hρ : MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r)) :
    ∃ ξ : Y → Measure Xf, (∀ y, IsFiniteMeasureOnCompacts (ξ y)) ∧
      HasContinuousFiberDensity (finitePlaneLevelTuple θ c b) μ ρ ξ := by
  let p : X → V := fun x => traceLevelTuple θ b ℝ (planeValueOver θ c ℝ x)
  have hp : Continuous p := (traceLevelLinear θ b ℝ).continuous_of_finiteDimensional.comp
    (continuous_planeValueOver θ c ℝ)
  have hq := continuous_finitePlaneLevelTuple θ c b
  apply exists_fiber_density_of_compact_open hq
  intro S hs ho
  obtain ⟨W,U,hW,hU,h₀,hWU⟩ := exists_separatedRowCutoff (p 0) (hs.image hq)
  obtain ⟨f,hf,hfs,hsub,hfi⟩ := exists_normalized_bump_along dz id
    continuous_id (0 : X) (U := p ⁻¹' U) ((hU.preimage hp).mem_nhds h₀) (fun _ hK _ => hK)
  let φ : SchwartzMap X ℂ := hfs.toSchwartzMap hf
  let g := compactOpenPlaneTest S φ
  have hg : IsPlaneWignerTest e θ c g := isPlaneWignerTest_of_schwartzBruhat e θ c hc hu _
    (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e S hs ho φ))
  let d₀ := planeLevelDensity e θ c b g hg.1.2.1
  have hD : IsPlaneLevelDensity e θ c b g d₀ := isPlaneLevelDensity_of_summable e θ c b hd g hg.1.2.1
    (summable_planePhaseIntegral_wigner e θ c hc hu hθ hd g hg)
  refine hW.finite_density hρ p _ f _ hfi ?_ d₀ ?_
  · intro t x ht hx
    apply hWU _ (hsub (subset_tsupport _ ht))
    refine mem_image_of_mem _ ?_
    by_contra hx'
    exact hx (by rw [openFiberTest_apply,indicator_of_notMem hx'])
  · intro k
    rw [hz,hD k]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have he : g z = f z.1 * (openFiberTest S hs ho z.2 : ℂ) := by
      by_cases hz : z.2 ∈ S <;> simp [g,compactOpenPlaneTest,openFiberTest_apply,hz,φ]
    exact congrArg (· * k (planeLevelClass θ c b z)) he

variable (dx dw) [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]

include hc hu hθ hd in
/-- Simultaneous real and finite normalization for any initial measures on
the diagonal and skew coordinates. -/
theorem exists_normalizedPlaneFamily :
    ∃ dy : Measure Aˣ, dy.IsHaarMeasure ∧ ∃ ν : rationalLevels θ → Measure Xf,
      IsNormalizedPlaneFamily e θ c b dx dw dy ν := by
  let dt : Measure A := addHaar
  let : dt.IsAddHaarMeasure := inferInstanceAs (addHaar (G := A)).IsAddHaarMeasure
  obtain ⟨dv,hv,dy,hy,hj⟩ := exists_measurePreserving_realPlaneLevelChart θ c hc b dx dw dt
  let : (dt.prod dt).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (dx.prod (dt.prod dt)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨μ,hμ,he⟩ := exists_addHaar_prod_right (dx.prod (dt.prod dt)) (planeHaar e)
  let η := (rectangleMeasure ℚ 1 r).map (joinRow r).symm
  let : η.IsAddHaarMeasure := (joinRow r).symm.isAddHaarMeasure_map (rectangleMeasure ℚ 1 r)
  obtain ⟨ρ,hρ,he'⟩ := exists_addHaar_prod_right dv η
  have hm : MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r) := by
    rw [he']
    have h : MeasurePreserving (joinRow r).symm (rectangleMeasure ℚ 1 r) η :=
      ⟨(joinRow r).symm.continuous.measurable,rfl⟩
    exact h.symm (joinRow r).symm.toHomeomorph.toMeasurableEquiv
  obtain ⟨ξ,hf,hξ⟩ := exists_finitePlaneDensity e θ c b hc hu hθ hd he hm
  exact ⟨dy,hy,_,dt,dv,μ,ρ,ξ,inferInstance,hv,hμ,hρ,hj,he,hm,hf,hξ,rfl⟩

end Langlands.Global.WeilSiegel
