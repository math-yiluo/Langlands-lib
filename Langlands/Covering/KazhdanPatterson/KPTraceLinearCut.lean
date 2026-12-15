import Langlands.Covering.KazhdanPatterson.KPTraceLinearSplitIntegral

/-! # Central cutoff on the canonical linear space -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
  {r : ℕ}
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open GeneralLinearGroupPoints PositiveRealTorus
local notation "A" => AdelicGroupPoints K GLG
local notation "π" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "R" => kpTraceLinearAction K r
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))

local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
private local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

variable (K r) in
/-- The norm-one matrix action as bounded operators on canonical automorphic functions. -/
def kpTraceLinearBoundedAction : N →* H →L[ℂ] H where
  toFun m := ((R) m).mkContinuous 1 (fun x => by rw [one_mul,kpTraceLinearAction.norm])
  map_one' := by ext1 x; exact LinearMap.congr_fun (map_one R) x
  map_mul' m n := by ext1 x; exact LinearMap.congr_fun (map_mul R m n) x

local notation "Z" => Subgroup.center N
local notation "B" => kpTraceLinearBoundedAction K r

theorem kpTraceLinearOperator.cut [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [(δ).IsHaarMeasure]
    (ρ : Measure Z) [SigmaFinite ρ] [IsFiniteMeasureOnCompacts ρ]
    {ψ : Z →* ℂˣ} {a : Z → ℂ} {Λ : Subgroup Z}
    (hψ : Continuous ψ) (ha : kpTraceCutoff Λ a)
    {k : N → ℂ} (hk : Continuous k) (hK : HasCompactSupport k)
    {T : H →L[ℂ] H} (hT : kpTraceLinearOperator k T) :
    ∃ U, kpTraceLinearOperator (kpTraceCutoffAverage (Z).subtype ψ ρ a k) U := by
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let j : Z →* N := {
    toFun z := z.val⁻¹
    map_one' := inv_one
    map_mul' z w := by
      change (z.val * w.val)⁻¹ = z.val⁻¹ * w.val⁻¹
      rw [show z.val * w.val = w.val * z.val from (Subgroup.mem_center_iff.mp z.property w.val).symm, mul_inv_rev] }
  have hj : Continuous j := continuous_subtype_val.inv
  let b : Z → ℂ := fun z => a z * (ψ z : ℂ)
  have hb : Continuous b := ha.1.mul (Units.continuous_val.comp hψ)
  have hB : HasCompactSupport b := ha.2.1.mul_right
  let P := integratedIsometricAction ρ ((B).comp j) (fun z => kpTraceLinearAction.norm (j z))
    (fun x => ((kpTraceLinearAction.continuous x).comp hj).aestronglyMeasurable) b
    (hb.integrable_of_hasCompactSupport hB)
  have hP (y : H) : P y = ∫ z, b z • R (j z) y ∂ρ := rfl
  refine ⟨P ∘L T, ?_, isTraceClass_postcomp _ _ hT.2.1, ?_⟩
  · intro x
    have he : kpTraceCutoffAverage (Z).subtype ψ ρ a k = kpTraceInsert ρ j b k := by
      funext g
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      change a z * (k (z.val * g) * (ψ z : ℂ)) = (a z * (ψ z : ℂ)) * k ((z.val⁻¹)⁻¹ * g)
      rw [inv_inv, mul_assoc, mul_comm (ψ z : ℂ)]
    rw [ContinuousLinearMap.comp_apply, hP, hT.1, he]
    exact (kpTraceInsert.integral ρ (δ) B x (kpTraceLinearAction.continuous x) hj hb hB hk hK).symm
  · intro x
    rw [ContinuousLinearMap.comp_apply, hP]
    apply integral_mem_of_forall_mem _ ((hb.smul ((kpTraceLinearAction.continuous (T x)).comp hj)).integrable_of_hasCompactSupport hB.smul_right)
    intro z
    exact (Cusp).smul_mem _ ((canonicalFullAEL2CuspidalSubrepresentation K GLG
      centralSplitTorusCharacter parabolicDynamic hGL).apply_mem_toSubmodule ((e).symm (j z).val) (hT.2.2 x))

theorem kpTraceLinearSlices.cutOperator [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [(δ).IsHaarMeasure]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ)
    (ρ : Measure Z) [SigmaFinite ρ] [IsFiniteMeasureOnCompacts ρ]
    {ψ : Z →* ℂˣ} {a : Z → ℂ} {Λ : Subgroup Z}
    (hψ : Continuous ψ) (ha : kpTraceCutoff Λ a)
    {v : Global.FinitePlace K} {k : AdelicGL K (r+1) → ℂ} (hs : kpTraceLinearSlices v (k ∘ (e)))
    (ht : IsAdelicTestFunction K GLG (k ∘ (e))) :
    ∃ U, kpTraceLinearOperator (kpTraceSplitCut d α c ρ ψ a k) U := by
  have he : k = (k ∘ (e)) ∘ (e).symm := by ext g; simp
  have hk : Continuous k := he.symm ▸ (ht.1.1.comp (e).symm.continuous)
  have hK : HasCompactSupport k := he.symm ▸ (ht.2.1.comp_homeomorph (e).symm.toHomeomorph)
  have h := kpTraceNormalizedSplit_test d α c hk hK
  exact (hs.splitOperator α c ht).cut ρ hψ ha h.1 h.2

end Langlands.KazhdanPatterson
