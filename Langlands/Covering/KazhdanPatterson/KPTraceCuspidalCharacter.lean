import Langlands.Covering.KazhdanPatterson.KPTraceLinearCut
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCenter
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre
import Langlands.Automorphic.GeneralLinearCanonicalFormClassNorm
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCutAction

/-! # The central action on a linear cuspidal closure -/
/-! # Canonical linear action in determinant norm coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj NNReal Classical
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "A" => AdelicGL K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
open Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.ContinuousRationalFunctions
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

local notation "Z" => Subgroup.center N
local notation "R" => kpTraceLinearAction K r
local notation "J" => canonicalL2Equiv K GLG
local notation "T" => canonicalTorus K GLG
local notation "i" => canonicalComponent K GLG

/-- The character of the norm-one scalar centre obtained from an idele class character. -/
def kpTraceCuspidalCharacter (r : ℕ) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) : Subgroup.center (AdelicGL.determinantNormOne K (r+1)) →* ℂˣ :=
  kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom

variable [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K r}
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}

private theorem form_central (hχ : S.HasCentralCharacter χ)
    (z : Z) {x : H} (f : S.Space)
    (hx : IsCanonicalGeneralLinearFormClass K r x (S.realization.toContinuous f)) :
    R z.val x = (kpTraceCuspidalCharacter r χ z : ℂ) • x := by
  let hs := isSplitComponent_canonicalComponent K GLG
  let hi := canonical_characterRestrict_injective K GLG centralSplitTorusCharacter hGL
  let := canonical_finiteIndex K GLG hGL
  let := normOneHaarRightInvariant K GLG (hGL).smooth (hGL).connectedSpace
  obtain ⟨I,hI,⟨u⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let hInv := haarQuotientMeasureRightInvariant K GLG T i hi I u hs.1.2
  let a := ((kpTraceNormOneCenter K (Nat.succ_pos r)).symm z).val
  let g := (e).symm z.val.val
  let b : ℂ := centralIdeleCharacter K χ a
  have hf : Automorphic.continuousRightAction K (r+1) ((e) g) (S.realization.toContinuous f) =
      b • S.realization.toContinuous f := by
    refine Subtype.ext (Subtype.ext (funext fun y => ?_))
    change ContinuousRationalFunctions.evaluate K (r+1) (S.realization.toContinuous f) (y * (e) g) =
      b * ContinuousRationalFunctions.evaluate K (r+1) (S.realization.toContinuous f) y
    rw [show (e) g = AdelicGL.scalar K (r+1) a from
      ((e).apply_symm_apply _).trans (kpTraceNormOneCenter_symm (Nat.succ_pos r) z).symm,
      ← (AdelicGL.scalar_commute K (r+1) a y).eq]
    exact S.realization.centralCharacter_evaluate χ hχ f a y
  unfold IsCanonicalGeneralLinearFormClass at hx
  have ht := hx.rightTranslate hInv g
  rw [hf] at ht
  have he := congrArg (⇑(J)) (ht.unique (hx.smul b))
  change (J) (quotientL2RightAction K GLG T i _ hInv g ((J).symm x)) = _ at he
  rw [canonicalL2Equiv_rightAction K GLG centralSplitTorusCharacter hGL, map_smul, LinearIsometryEquiv.apply_symm_apply] at he
  exact he

/-- The idele class character acts on the entire Hilbert closure of the forms. -/
theorem kpTraceLinearAction.central (hχ : S.HasCentralCharacter χ) (z : Z)
    (x : H) (hx : x ∈ cuspidalRealizationClosure K r S) :
    R z.val x = (kpTraceCuspidalCharacter r χ z : ℂ) • x := by
  let L := kpTraceLinearBoundedAction K r z.val -
    (kpTraceCuspidalCharacter r χ z : ℂ) • ContinuousLinearMap.id ℂ (H)
  have hle : cuspidalRealizationClosure K r S ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro y ⟨f,hy⟩
    exact sub_eq_zero.mpr (form_central hχ z f hy)
  exact sub_eq_zero.mp (hle hx)

open Langlands.Analysis Langlands.Analysis.OperatorIdeals
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
private local instance (s : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r s.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- On the matching summand the cutoff contributes just its mass. -/
theorem kpTraceLinearOperator.cut_trace
    [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [(δ).IsHaarMeasure]
    {Γ : Subgroup N} (t : KPTraceCentralTest Γ) (s : KPLinearIndex K r)
    (hχ : s.val.HasCentralCharacter χ) (hω : t.ω = kpTraceCuspidalCharacter r χ)
    {P U : H →L[ℂ] H} {c : ℂ}
    (hP : kpTraceLinearOperator t.cut P) (hU : kpTraceLinearOperator t.f (c • U)) :
    operatorTrace (kpLinearCompression K r P s) =
      ((∫ z, t.w z ∂t.μ) * c) * operatorTrace (kpLinearCompression K r U s) := by
  have he : kpLinearCompression K r P s =
      ((∫ z, t.w z ∂t.μ) * c) • kpLinearCompression K r U s := by
    ext1 x
    have h (z : Z) (g : N) : R (z.val * g) x.val = (t.ω z : ℂ) • R g x.val := by
      rw [← Subgroup.mem_center_iff.mp z.property g, map_mul, Module.End.mul_apply,
        kpTraceLinearAction.central hχ z _ x.property, map_smul, hω]
    have hx := t.integral_cut_smul (δ) (kpTraceLinearAction.continuous x.val) h
    rw [t.cutScalar_self] at hx
    have hEq : P x.val = (∫ z, t.w z ∂t.μ) • (c • U) x.val :=
      (hP.1 x.val).trans (hx.trans (congrArg ((∫ z, t.w z ∂t.μ) • ·) (hU.1 x.val).symm))
    rw [_root_.smul_apply, smul_smul] at hEq
    change (cuspidalRealizationClosure K r s.val).orthogonalProjectionOnto (P x.val) = _
    rw [hEq, map_smul]
    rfl
  rw [he, operatorTrace_smul_any]

end Langlands.KazhdanPatterson
