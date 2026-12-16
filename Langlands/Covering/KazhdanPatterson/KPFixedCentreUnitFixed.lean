import Langlands.Covering.KazhdanPatterson.KPFixedCentreProductComparison
import Langlands.Covering.KazhdanPatterson.KPTraceLinearFixed
import Langlands.Covering.KazhdanPatterson.KPLocalLiftedIwahori

/-! # Fixed vectors from the full local unit factors -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula
open scoped Classical RestrictedProduct CompactlySupported

/-- A single left symmetry of a local factor fixes the range of the cut
operator. The compact representative need not itself have the symmetry. -/
theorem HasKPTestProduct.fixed {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [DiscreteTopology Γ]
    {t : KPTraceCentralTest Γ} [t.μ.IsHaarMeasure]
    {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
    {p : (Πʳ i, [G i, K i]) →* H} {f : ∀ i, G i → ℂ} (ht : HasKPTestProduct p t.full f)
    (hsur : Function.Surjective p) (i : ι) (k : G i) (hk : ∀ x, f i (k * x) = f i x)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : H →* (E →L[ℂ] E)) (hc : ∀ y, Continuous fun g => R g y)
    (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
    (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    {T : E →L[ℂ] E} (hT : ∀ y, T y = ∫ g, t.cut g • R g y ∂dg) (y : E) :
    R (p (RestrictedProduct.mulSingle K i k)) (T y) = T y := by
  let := discreteTopology_subgroupOf Γ (Subgroup.center H)
  let j : C(Unit,H) := ContinuousMap.const _ (p (RestrictedProduct.mulSingle K i k))
  let a : C_c(Unit,ℂ) := ⟨ContinuousMap.const _ 1, HasCompactSupport.of_compactSpace _⟩
  let η := Measure.dirac ()
  let s := t.translate η j a
  have hs : HasKPTestProduct p s.full f := by
    have he : kpTraceInsertAt (Y := G) η i (fun _ => k) a f = f := by
      unfold kpTraceInsertAt
      have he' : kpTraceInsert η (fun _ => k) a (f i) = f i := by
        funext x
        rw [kpTraceInsert, show η = Measure.dirac () from rfl, integral_dirac]
        change 1 * f i (k⁻¹ * x) = f i x
        rw [one_mul, ← hk (k⁻¹ * x),mul_inv_cancel_left]
      rw [he',Function.update_eq_self]
    rw [← he]
    exact HasKPTestProduct.translateAt (W := Unit) (X := fun _ => Unit) (G := G) (K := K)
      (p := p) (f := f) t (fun _ => η) (fun _ => j) (fun _ => a)
      (fun _ => i) (fun _ _ => k) (fun _ _ => rfl) ht ()
  let ρ : Representation ℂ H E :=
    { toFun g := (R g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g h; rw [map_mul]; rfl }
  have he := t.integral_cut_eq_of_full_eq ρ (fun g => (R g).continuous) hc hΓ dg s rfl rfl
    (ht.unique hsur hs) y
  have hi := (t.translate_action η j a dg R hc y).symm.trans he.symm
  rw [show η = Measure.dirac () from rfl, integral_dirac] at hi
  rw [hT]
  exact (one_smul ℂ _).symm.trans hi

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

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
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option quotPrecheck false
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "R" => kpTraceLinearAction K r
open JacquetLanglands
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "P" => kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 (r+1)
open scoped CompactlySupported
open KPTraceCoverData
open private linear_open from Langlands.Covering.KazhdanPatterson.KPFixedCentreLinearProduct
open private periodic_right from Langlands.Covering.KazhdanPatterson.KPTraceCentralRange

namespace KPTraceCoverData
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "I" => KTheory.NumberFieldPlace K
local notation "B" => kpTraceLinearBoundedAction K r

/-- The two factors are compatible spherical units at every finite place
outside the exceptional set. -/
def HasOutsideUnits (V : Finset (Global.FinitePlace K))
    (f : ∀ w : I, (L) w → ℂ) (F : ∀ i, (C.datum.localCocycle i).Extension → ℂ) : Prop :=
  ∀ w : {v // v ∉ V}, C.IsTameUnitPair w.val (f (.inl w.val)) (F (.inl w.val))

variable {V : Finset (Global.FinitePlace K)}
variable {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
  {F : ∀ i, (C.datum.localCocycle i).Extension → ℂ}

theorem HasOutsideUnits.cover (h : C.HasOutsideUnits V f F) (w : {v // v ∉ V})
    (k : (C.datum.localCocycle (.inl w.val)).Extension) (hk : k ∈ C.datum.liftedLevel (.inl w.val))
    (x : (C.datum.localCocycle (.inl w.val)).Extension) : F (.inl w.val) (k * x) = F (.inl w.val) x := by
  obtain ⟨hv,χ,ψ,_,_,_,_,hu⟩ := h w
  let j := C.traceLocalEquiv w.val
  have hk' := (C.traceLocalEquiv_level w.val hv (j.symm k)).mp (by
    change j (j.symm k) ∈ _
    rwa [MulEquiv.apply_symm_apply])
  have hh := hu.biInvariant (j.symm k) hk' 1 (C.tameSplit w.val hv).lift.range.one_mem (j.symm x)
  simpa only [j, mul_one, Function.comp_apply, map_mul, MulEquiv.apply_symm_apply] using hh

theorem HasOutsideUnits.linear (h : C.HasOutsideUnits V f F) (w : {v // v ∉ V})
    (g : FiniteLocalGL K (r+1) w.val) (hg : g ∈ sphericalSubgroup (padicField w.val) r)
    (x : (L) (.inl w.val)) :
    f (.inl w.val) (kpTraceLinearCoordinate w.val g * x) = f (.inl w.val) x := by
  obtain ⟨_,χ,ψ,_,_,_,hu,_⟩ := h w
  have hg' := kpTraceLinearCoordinate.integral w.val g hg
  change kpTraceLinearCoordinate w.val g ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1))
    (kpNumberFieldIntegralRings (K := K) (.inl w.val)) at hg'
  rw [kpNumberFieldIntegralRings_finite_eq] at hg'
  simpa only [mul_one] using! hu.biInvariant _ hg' 1 (Subgroup.one_mem _) x

variable [T2Space (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]

variable [DiscreteTopology (adelicDeterminantNormOneRational K (r+1))]
  {t : KPTraceCentralTest (adelicDeterminantNormOneRational K (r+1))} [t.μ.IsHaarMeasure]

/-- The ordinary cut operator has spherical image outside the exceptional set. -/
theorem HasOutsideUnits.linearFixed (h : C.HasOutsideUnits V f F)
    (hf : IsKPRestrictedTest J (kpTraceLinearRestriction (Nat.succ_ne_zero r) t.ω) f)
    (ht : IsLinearProduct t.full f) {T : H →L[ℂ] H} (hT : kpTraceLinearOperator t.cut T) :
    kpTraceLinearFixed V T := by
  obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  have hΓ (z : Subgroup.center N) (hz : z.val ∈ Δ) (x : H) : B z.val x = x := by
    let : MeasurableSpace (LeftQuotient Δ) := borel _
    have : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
    have hν := (kpTraceLinearQuotientHomeomorph.compatible (K := K) (r := r)).right_invariant
    apply (kpTraceLinearUnitary K r).injective
    exact (kpTraceLinearUnitary.intertwine hν z.val x).trans (periodic_right _ hν z hz _)
  intro v hv x g hg
  have hq := ht.quotient (Nat.succ_ne_zero r) t.continuous_char hf
  have he := hq.fixed (linear_open (Nat.succ_ne_zero r)).surjective (.inl v)
    (kpTraceLinearCoordinate v g) (h.linear C ⟨v,hv⟩ g hg) B kpTraceLinearAction.continuous hΓ δ
    (T := T) hT.1 x
  have hsingle : P (RestrictedProduct.mulSingle J (.inl v) (kpTraceLinearCoordinate v g)) =
      ((d) ((e) (kpLinearPlaceMap K r v g))).2 := by
    change ((d) (Q (RestrictedProduct.mulSingle J (.inl v) (kpTraceLinearCoordinate v g)))).2 = _
    rw [kpTraceLinearCoordinate.single]
  rw [hsingle] at he
  change R ((d) ((e) (kpLinearPlaceMap K r v g))).2 (T x) = T x at he
  rw [kpTraceLinearAction.split, ContinuousMulEquiv.symm_apply_apply] at he
  exact he

end KPTraceCoverData
end Langlands.KazhdanPatterson
