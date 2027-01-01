import Langlands.Covering.KazhdanPatterson.KPLeviLevelTest
import Langlands.Covering.KazhdanPatterson.KPTameWordKernel
import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Representation.Unitary.IntegratedOperator

/-! # The full covering integral in an adelic unitary action -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula RestrictedTensor
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl inl_mul_sectionMap sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
section Unit
variable {A : Type} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)

omit [NeZero n] in
/-- The compact anti-genuine unit is invariant on the left under the lifted level. -/
theorem kpTraceTailUnit_mul (ε : A →* ℂˣ) (w : KTheory.NumberFieldPlace K)
    (hw : w ∈ kpNumberFieldTamePlaces (K := K) n)
    (k : (D.localCocycle w).Extension) (hk : k ∈ D.liftedLevel w) (x : (D.localCocycle w).Extension) :
    kpTraceTailUnit D ε w (k * x) = kpTraceTailUnit D ε w x := by
  let U := GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings (K := K) w)
  have he : adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r w = U := ite_eq_left hw
  by_cases hx : x.right ∈ U
  · let z := inl (D.localCocycle w) x.left
    let y := sectionMap (D.localCocycle w) x.right
    have hy : y ∈ D.liftedLevel w := by
      rw [D.mem_liftedLevel_iff, he]
      exact ⟨rfl,hx⟩
    have hc : k * z = z * k := Subgroup.mem_center_iff.mp ((D.localCocycle w).inl_mem_center x.left) k
    have hxy : z * y = x := inl_mul_sectionMap _ x
    calc
      _ = kpTraceTailUnit D ε w (z * (k * y)) := by rw [← mul_assoc, ← hc, mul_assoc, hxy]
      _ = kpTraceTailUnit D ε w (z * y) := by
        unfold z
        rw [kpTraceTailUnit_genuine, kpTraceTailUnit_genuine,
          kpTraceTailUnit_on_level D ε w hw _ ((D.liftedLevel w).mul_mem hk hy),
          kpTraceTailUnit_on_level D ε w hw _ hy]
      _ = _ := by rw [hxy]
  · have hk' := ((D.mem_liftedLevel_iff w k).mp hk).2
    rw [he] at hk'
    have h : (k * x).right ∉ U := fun h => hx ((U.mul_mem_cancel_left hk').mp h)
    rw [kpTraceTailUnit, kpTraceTailUnit, ite_eq_right h, ite_eq_right hx]
end Unit

namespace KPTraceCoverData
variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "Z" => C.datum.cocycle.Extension
local notation "cov" => isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace Z := C.datum.adelicTopology
private local instance : IsTopologicalGroup Z := C.datum.adelic_isTopologicalGroup C.levels
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : LocallyCompactSpace Z := (cov).locallyCompactSpace
private local instance : T2Space Z := (cov).t2Space
private local instance : SecondCountableTopology Z := (cov).secondCountableTopology
private local instance : (coverHaarMeasure cov).IsHaarMeasure := isHaarMeasure_coverHaarMeasure cov

variable {C} {V : Finset (FinitePlace K)}
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "atV" => fun w : W => (Sum.inl w.val : KTheory.NumberFieldPlace K)

/-- At each outside place the corresponding lift acts trivially on the left
of the restricted tensor with compact unit tail. -/
theorem IsUniformOutside.tail_mul (hV : C.IsUniformOutside V)
    {u : ∀ i, (C.datum.localCocycle i).Extension → ℂ} (hu : C.datum.IsGenuineLocalFactors C.ε.val⁻¹ u)
    (ht : ∀ w : W, u (atV w) = kpTraceTailUnit C.datum C.ε.val (atV w)) (v : W)
    (k : (C.datum.localCocycle (atV v)).Extension) (hk : k ∈ C.datum.liftedLevel (atV v)) (g : Z) :
    C.datum.restrictedTensor u (C.datum.localEmbedding (atV v) k * g) = C.datum.restrictedTensor u g := by
  obtain ⟨y,rfl⟩ := C.datum.coverMap_surjective g
  change C.datum.restrictedTensor u (C.datum.coverMap (RestrictedProduct.mulSingle C.datum.liftedLevel
    (atV v) k) * C.datum.coverMap y) = _
  rw [← map_mul, hu.restrictedTensor_coverMap, hu.restrictedTensor_coverMap]
  refine finprod_congr fun i => ?_
  by_cases hi : i = atV v
  · subst i
    rw [RestrictedProduct.mul_apply,RestrictedProduct.mulSingle_eq_same,ht v]
    exact kpTraceTailUnit_mul C.datum C.ε.val _ (hV v).1 k hk _
  · rw [RestrictedProduct.mul_apply,RestrictedProduct.mulSingle_eq_of_ne _ _ hi,one_mul]

namespace AdelicUnitaryAction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : C.AdelicUnitaryAction H)

/-- The full integral with the cover Haar normalization used in `kpTraceCoverIntegral`. -/
def compactOperator (k : Z → ℂ) (hk : Continuous k) (hK : HasCompactSupport k) : H →L[ℂ] H :=
  integratedIsometricAction (coverHaarMeasure cov) π.action π.isometry
    (fun x => (π.continuous x).aestronglyMeasurable) k (hk.integrable_of_hasCompactSupport hK)

theorem compactOperator_apply (k : Z → ℂ) (hk : Continuous k) (hK : HasCompactSupport k) (x : H) :
    π.compactOperator k hk hK x = ∫ g, k g • π.action g x ∂coverHaarMeasure cov := rfl

theorem compactOperator_fixed (k : Z → ℂ) (hk : Continuous k) (hK : HasCompactSupport k)
    (z : Z) (hz : ∀ g, k (z * g) = k g) (x : H) :
    π.action z (π.compactOperator k hk hK x) = π.compactOperator k hk hK x := by
  have hi := isometricActionIntegrand_integrable (coverHaarMeasure cov) π.action π.isometry
    (fun y => (π.continuous y).aestronglyMeasurable) k (hk.integrable_of_hasCompactSupport hK) x
  rw [compactOperator_apply, ← (π.action z).integral_comp_comm hi]
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := coverHaarMeasure cov)
    (fun g => k g • π.action g x) z)
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [map_smul, hz, map_mul]
  rfl

theorem compactOperator_outside (hV : C.IsUniformOutside V)
    {u : ∀ i, (C.datum.localCocycle i).Extension → ℂ} (hu : C.datum.IsGenuineLocalFactors C.ε.val⁻¹ u)
    (ht : ∀ w : W, u (atV w) = kpTraceTailUnit C.datum C.ε.val (atV w))
    (hk : Continuous (C.datum.restrictedTensor u)) (hK : HasCompactSupport (C.datum.restrictedTensor u)) (x : H) :
    π.compactOperator (C.datum.restrictedTensor u) hk hK x ∈
      fixedSubspace (π.action.comp (C.outsideLift V).subtype) := by
  apply π.fixed_outsideLift V
  intro v k h
  exact π.compactOperator_fixed _ hk hK _ (hV.tail_mul hu ht v k h) x

end AdelicUnitaryAction
end KPTraceCoverData
end Langlands.KazhdanPatterson
