import Langlands.Covering.KazhdanPatterson.KPArchimedeanOrbitIsolation
import Langlands.Global.AdelicGLDeterminantNormOne
import Langlands.Global.RankinSelberg.ArchimedeanDeterminantProducts

/-! # Norm-one slices for finite globalization tensors -/

noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped NNReal CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open RankinSelbergGlobal.DeterminantProducts GlobalizationTensor

attribute [local instance] globalTestIsAffine globalTestSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

/-- Unit determinant norms at each prescribed finite place ensure the entire
finite support satisfies the slice hypothesis of archimedean isolation at a
rational matrix of determinant one. -/
def KPNormOneTensorStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) (q : RationalGL K n), q.val.det = 1 →
    ∀ (S : Finset (FinitePlace K)) (Φ : ∀ v, SchwartzBruhat (FiniteLocalGL K n v)),
    (∀ v ∈ S, ∀ g, Φ v g ≠ 0 → ‖g.val.det‖ = 1) →
    ∀ y ∈ tsupport (finiteTest K n S Φ).val,
      (GeneralLinearGroupPoints.adelicHomeomorph K n).symm
        (AdelicGL.pair K n (AdelicGL.infinite K n (AdelicGL.rational K n q)) y) ∈
          normOneSubgroup K GLₙ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem kpNormOneTensor : KPNormOneTensorStatement.{u} := by
  intro K _ _ n q hq S Φ hΦ y hy
  let b := (finiteTest K n S Φ).val
  have hcl : IsClosed (Function.support b) := (b.isLocallyConstant.isOpen_fiber 0).isClosed_compl
  have hne : b y ≠ 0 := closure_minimal Set.Subset.rfl hcl hy
  unfold b at hne
  rw [finiteTest_apply] at hne
  have haway : (FiniteAdelicGL.splitAtPlaces K n (· ∈ S) y).2 ∈
      FiniteAdelicGL.awayIntegral K n (· ∈ S) := by
    by_contra h
    exact right_ne_zero_of_mul hne (Set.indicator_of_notMem h _)
  have hfin (v : FinitePlace K) : ‖(FiniteAdelicGL.localProjection K n v y).val.det‖ = 1 := by
    by_cases hv : v ∈ S
    · apply hΦ v hv
      exact fun h => left_ne_zero_of_mul hne (Finset.prod_eq_zero (Finset.mem_univ ⟨v, hv⟩) h)
    · exact norm_det_localIntegral K v n _ ((FiniteAdelicGL.mem_awayIntegral K n _ _).mp haway ⟨v, hv⟩)
  rw [GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm,
    ContinuousMulEquiv.apply_symm_apply]
  let g₀ := AdelicGL.infinite K n (AdelicGL.rational K n q)
  let G := AdelicGL.pair K n g₀ y
  let a := Matrix.GeneralLinearGroup.det G
  have hinf : a.val.1 = 1 := by
    let p : Adeles K →+* InfiniteAdeles K := RingHom.fst _ _
    change p (Matrix.det G.val) = 1
    rw [p.map_det]
    change (AdelicGL.infinite K n (AdelicGL.pair K n g₀ y)).val.det = 1
    rw [AdelicGL.infinite_pair]
    change ((q.val.map (algebraMap K (Adeles K))).map p).det = 1
    change (p.mapMatrix ((algebraMap K (Adeles K)).mapMatrix q.val)).det = 1
    rw [← p.map_det, ← (algebraMap K (Adeles K)).map_det, hq, map_one, map_one]
  have hlocal (v : FinitePlace K) : ‖a.val.2 v‖ = 1 := by
    change ‖finiteProjection K v (Matrix.det G.val)‖ = 1
    rw [(finiteProjection K v).map_det]
    change ‖(FiniteAdelicGL.localProjection K n v (AdelicGL.finite K n
      (AdelicGL.pair K n g₀ y))).val.det‖ = 1
    rw [AdelicGL.finite_pair]
    exact hfin v
  change IdeleAbsoluteValue.full K a = 1
  apply Units.ext
  apply NNReal.eq
  rw [IdeleAbsoluteValue.coe_full, hinf]
  simp [hlocal]
  apply Finset.prod_eq_one
  intro v _
  change ‖(1 : InfiniteCompletion K v)‖ ^ v.mult = 1
  rw [norm_one, one_pow]

end Langlands.TraceFormula
