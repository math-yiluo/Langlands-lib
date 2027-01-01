import Langlands.Covering.KazhdanPatterson.KPArchPairedLocal
import Langlands.Covering.KazhdanPatterson.KPArchPairedTensor
import Langlands.Covering.KazhdanPatterson.KPTraceProductCompression
import Langlands.Covering.KazhdanPatterson.KPTraceArchBlockProjection
import Langlands.Covering.KazhdanPatterson.KPTraceCoverBox
import Langlands.Covering.KazhdanPatterson.KPTraceRadialPowers

/-! # Comparison of radial convolution scales on the infinite block -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField KTheory
open Langlands.Analysis Langlands.TraceFormula Langlands.Automorphic
open ArchimedeanGL ArchimedeanUnitary KPArchRadial KPArchRadial.ComplexPlace
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "J" => ↥(kpArchimedeanPlaces K)
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "G" => InfiniteAdelicGL K (r+1)
local notation "mArch" => ArchimedeanGL.leftHaarMeasure K (r+1)
local notation "d₀" => kpCenterDegree (r+1) n c
local notation "β" => fun _ : I => (d₀ : ℝ≥0)⁻¹
private local instance : MeasurableSpace G := ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace G := ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)

theorem archBlockProjection_eq : ⇑(kpArchBlockProjection D) = (D).kpBlockInfinite := by
  funext y
  apply (infiniteCoordinates K (r+1)).injective
  rw [RestrictedProductCocycleData.kpBlockInfinite,ContinuousMulEquiv.apply_symm_apply]
  funext v
  change kpAdelicGLEval (r+1) (.inr v) (kpNumberFieldAdelicProjection D
    ((D).coverMap (kpArchFamily D (kpArchBlockFamily D y)))) = _
  rw [kpAdelicGLEval_projection_coverMap]
  rfl

variable [IsTotallyComplex K] [MeasurableSpace (GeneralLinear (r+1) ℂ)]
  [BorelSpace (GeneralLinear (r+1) ℂ)] (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ]
  (R : NumberField.InfinitePlace K → ℝ)

private def ordinaryPullback (j : ℕ) : ∀ w : V, (B) w → ℂ
  | .inl _ => 0
  | .inr v => fun x => linearPower (IsTotallyComplex.isComplex v) μ n (R v) j x.right

private theorem ordinary_tensor [Fintype ↥(kpArchimedeanPlaces K)] :
    IsPowerTensor (kpArchBlockProjection D) (fun i j => C.ordinaryPullback μ R j i.val)
      (archLinearPower μ n R) := by
  intro j y
  let e : I ≃ J := Equiv.ofInjective _ Sum.inr_injective
  rw [C.archBlockProjection_eq, ← Equiv.prod_comp e (fun i => C.ordinaryPullback μ R j i.val (y i))]
  unfold archLinearPower
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (linearPower (IsTotallyComplex.isComplex v) μ n (R v) j)
    (congrFun ((infiniteCoordinates K (r+1)).apply_symm_apply (fun w => (y ⟨.inr w,w,rfl⟩).right)) v)

/-- The ratio of the infinite convolution scales is determined by block
volumes and the degree factor at each complex place. -/
def PairedPowersStatement [Fintype ↥(kpArchimedeanPlaces K)] : Prop :=
  letI := C.topology
  letI := C.group
  ∀ [∀ w : V, MeasurableSpace ((B) w)] [∀ w : V, BorelSpace ((B) w)]
    [MeasurableSpace (P)] [BorelSpace (P)],
    ∃ (γ : Measure (P)) (x y : ℝ), IsHaarMeasure γ ∧
      IsScaledPowerFamily mArch (archLinearPower μ n R) x ∧
      C.CoverPowers γ (C.radialCoverFamily μ R (β)) y ∧
      ∀ U : Set G, MeasurableSet U → ((mArch).real U : ℂ) * y =
        γ.real ((D).kpBlockInfinite ⁻¹' U) * (∏ _v : I, (n : ℂ)^(r+1) / (d₀ : ℂ)) * x

theorem pairedPowers [Fintype ↥(kpArchimedeanPlaces K)] : C.PairedPowersStatement μ R := by
  let := C.topology
  let := C.group
  intro _ _ ms hs
  obtain ⟨_,_,_,ht,hsc,hl,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have hb : @BorelSpace (P) _ MeasurableSpace.pi := by infer_instance
  have he : ms = MeasurableSpace.pi := hs.measurable_eq.trans hb.measurable_eq.symm
  subst ms
  let m : ∀ w : V, Measure ((B) w) := fun _ => haar
  have hm : ∀ w, IsHaarMeasure (m w) := fun _ => by unfold m; infer_instance
  have hμ (w : V) := kpTrace_local_cover_Haar C.datum C.proj w (m w)
  have : ∀ i : J, IsMulRightInvariant (m i.val) := fun i => (hμ i.val).2.1
  have : ∀ i : J, IsInvInvariant (m i.val) := fun i => (hμ i.val).2.2
  let f := fun (i : J) j => C.ordinaryPullback μ R j i.val
  let g := fun (i : J) j => C.radialCoverFamily μ R (β) j i.val
  let ρ := ((d₀ : ℝ≥0)⁻¹ : ℝ) * (n : ℝ)^(r+1)
  have hp (i : J) : ∃ a, IsScaledPowerFamily (m i.val) (f i) a ∧
      IsScaledPowerFamily (m i.val) (g i) (ρ * a) := by
    obtain ⟨w,v,rfl⟩ := i
    obtain ⟨a,ha⟩ := pairedLocal (IsTotallyComplex.isComplex v) C μ (m (.inr v))
    have hd : 0 < (d₀ : ℝ≥0)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr
      (Nat.pos_of_dvd_of_pos (kpCenterDegree_dvd _ _ _) (NeZero.pos n)))
    exact ⟨a,ha (R v) _ (NNReal.coe_pos.mpr hd)⟩
  choose a ha hg using hp
  obtain ⟨hsur,hprop,_⟩ := kpArchBlockProjection_spec D C.levels C.proj
  obtain ⟨x,y,hx,hy,he⟩ := pairedTensor («G» := fun i : J => (B) i.val) (kpArchBlockProjection D)
    (fun i => m i.val) mArch hprop hsur f g _ a (fun _ => ρ) ha hg (C.ordinary_tensor μ R)
  have hsym (i : J) : HasSphericalSymmetry (g i 1) := by
    obtain ⟨w,v,rfl⟩ := i
    exact (coverPower_symmetry (IsTotallyComplex.isComplex v) C μ (R v) 1).const_mul ((β) v : ℂ)
  refine ⟨_,x,y,inferInstance,hx,⟨inferInstance,hy,
    (HasSphericalSymmetry.prod hsym).smoothing _ (hy.integrable 1)⟩,?_⟩
  intro U hU
  have h := congrArg Complex.ofReal (he U hU)
  rw [C.archBlockProjection_eq] at h
  let e : I ≃ J := Equiv.ofInjective _ Sum.inr_injective
  rw [← Equiv.prod_comp e (fun _ => ρ)] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_prod, ρ, NNReal.coe_inv, NNReal.coe_natCast,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_inv_mul] using h

end Langlands.KazhdanPatterson.KPTraceCoverData
