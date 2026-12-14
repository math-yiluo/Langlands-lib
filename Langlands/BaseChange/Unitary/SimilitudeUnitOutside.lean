import Langlands.BaseChange.Unitary.SimilitudeFiniteOrbitalData
import Langlands.BaseChange.Unitary.SimilitudeFiniteOutsideTests
import Langlands.BaseChange.Unitary.SimilitudeTensorLevelProduct
import Langlands.BaseChange.Unitary.SimilitudeIsolatingTestsExist
import Langlands.Representation.Hecke.TestFunction

/-! # Assembling isolating tests from unit matches off a finite set -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary
variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "Gsim" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "j" => AffineWeil.unit k L Gsim
local notation "τ" => unitGaloisAut k L Gsim D.generator
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L Gsim
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L Gsim
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L Gsim
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L Gsim).X
local notation "V" => Langlands.Global.FinitePlace k
local notation "gAt[" v ", " g "]" => atPlace k Gsim (.inr v) (rational k Gsim g)
local notation "twistAt[" v "]" =>
  GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))

private local instance : DecidableEq V := Classical.decEq _
set_option Elab.async false
local notation "X[" v "]" => PlaceGroupPoints k Gsim (Sum.inr v)
local notation "Y[" v "]" => PlaceGroupPoints k H (Sum.inr v)
private local instance (v : V) : IsTopologicalGroup Y[v] :=
  (H).affinePointsIsTopologicalGroup (placeCompletion k (.inr v))
private local instance (v : V) : LocallyCompactSpace Y[v] :=
  (H).affinePointsLocallyCompactSpace (placeCompletion k (.inr v))
private local instance (v : V) : T2Space Y[v] :=
  (H).affinePointsT2Space (placeCompletion k (.inr v))

/-- The functions and ambient measures of one finite component. -/
structure SimilitudeFiniteComponent (v : V) where
  baseMeasure : Measure X[v]
  upperMeasure : Measure Y[v]
  haar : baseMeasure.IsHaarMeasure
  haar' : upperMeasure.IsHaarMeasure
  f : SchwartzBruhat X[v]
  φ : SchwartzBruhat Y[v]

/-- Match and nonvanishing at the auxiliary places, and transport alone
at the prescribed place. -/
def SimilitudeFiniteComponent.Matches (g : RationalGroupPoints k Gsim) (v : V)
    (A : SimilitudeFiniteComponent D v) : Prop :=
  ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) A.baseMeasure)
    (m' : SimilitudeLocalOrbitalMeasures twistAt[v] A.upperMeasure),
    SimilitudeLocalTestsMatch iG j τ l v m m' false A.f A.φ (decide (v ≠ D.v₀)) ∧
    (v ≠ D.v₀ → ∀ r : SimilitudeFibreRepresentatives (MonoidHom.id _)
      (SimilitudeStablyConjugate gAt[v, g]), (∑ z, m.value A.f (r.point z)) ≠ 0)

/-- The two indicators with ambient measures giving both levels mass one. -/
def SimilitudeFiniteComponent.IsUnitPair (v : V) (A : SimilitudeFiniteComponent D v)
    (K : OpenSubgroup X[v]) (J : OpenSubgroup Y[v]) : Prop :=
  A.baseMeasure K = 1 ∧ A.upperMeasure J = 1 ∧
  (∀ z, A.f z = (K : Set X[v]).indicator (fun _ => (1 : ℂ)) z) ∧
  (∀ z, A.φ z = (J : Set Y[v]).indicator (fun _ => (1 : ℂ)) z)

/-- The required unit comparisons away from a finite set, with compact
open products and invariant upper levels. -/
structure SimilitudeUnitOutside (g : RationalGroupPoints k Gsim) where
  S : Finset V
  retained : D.v₀ ∈ S ∧ D.v₁ ∈ S ∧ D.vD ∈ S
  K : ∀ v, OpenSubgroup X[v]
  J : ∀ v, OpenSubgroup Y[v]
  compact : ∀ v, IsCompact (K v : Set X[v])
  compact' : ∀ v, IsCompact (J v : Set Y[v])
  compactProduct : IsCompact {x | ∀ v, finiteTensorProjection k Gsim v x ∈ K v}
  compactProduct' : IsCompact {x | ∀ v, finiteTensorProjection k H v x ∈ J v}
  openProduct : IsOpen {x | ∀ v, finiteTensorProjection k Gsim v x ∈ K v}
  openProduct' : IsOpen {x | ∀ v, finiteTensorProjection k H v x ∈ J v}
  stable : ∀ v ∉ S, (J v).toSubgroup.map twistAt[v] = (J v).toSubgroup
  unit : ∀ v ∉ S, ∃ A : SimilitudeFiniteComponent D v,
    A.IsUnitPair D v (K v) (J v) ∧ A.Matches D g v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
private theorem choose_component (g : RationalGroupPoints k Gsim)
    (U : SimilitudeUnitOutside D g)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (y : AdelicGroupPoints k H) (hy : IsSimilitudeAdelicNormClass j τ l g y)
    (P : SimilitudeFiniteComponent D D.v₀) (v : V) :
    ∃ A : SimilitudeFiniteComponent D v,
      (∀ h : v = D.v₀, (h ▸ A : SimilitudeFiniteComponent D D.v₀) = P) ∧
      (v = D.v₁ → A.baseMeasure = Measure.haar ∧ A.upperMeasure = Measure.haar) ∧
      (v ∉ U.S → A.IsUnitPair D v (U.K v) (U.J v)) ∧
      (v ≠ D.v₁ → A.Matches D g v) := by
  by_cases hv : v = D.v₀
  · subst v
    obtain ⟨B⟩ := nonempty_similitudeFiniteOrbitalData D D.v₀ P.baseMeasure P.upperMeasure P.haar P.haar'
    refine ⟨P, fun _ => rfl, fun h => (D.stabilizer_ne h.symm).elim,
      fun h => (h U.retained.1).elim, fun _ => ⟨B.m, B.m', ?_, fun h => (h rfl).elim⟩⟩
    rw [decide_eq_false (not_not.mpr rfl)]
    exact B.match_prescribed D D.v₀ P.f P.φ
  by_cases ht : v = D.v₁
  · subst v
    exact ⟨⟨Measure.haar, Measure.haar, inferInstance, inferInstance, 0, 0⟩,
      fun h => (hv h).elim, fun _ => ⟨rfl, rfl⟩, fun h => (h U.retained.2.1).elim,
      fun h => (h rfl).elim⟩
  by_cases hs : v ∈ U.S
  · obtain ⟨B⟩ := nonempty_similitudeFiniteOrbitalData D v Measure.haar Measure.haar
      (by infer_instance) (by infer_instance)
    obtain ⟨f, φ, hm, hn⟩ := B.exists_match D v g hg y hy
    refine ⟨⟨_, _, B.m.haar, B.m'.haar, f, φ⟩, fun h => (hv h).elim,
      fun h => (ht h).elim, fun h => (h hs).elim,
      fun _ => ⟨B.m, B.m', ?_, fun _ r => (hn r).trans_ne one_ne_zero⟩⟩
    rw [decide_eq_true hv]
    exact hm
  obtain ⟨A, hu, hm⟩ := U.unit v hs
  exact ⟨A, fun h => (hv h).elim, fun h => (ht h).elim, fun _ => hu, fun _ => hm⟩

/-- Isolating tests with the prescribed local component and measures. -/
theorem SimilitudeUnitOutside.isolate (g : RationalGroupPoints k Gsim)
    (U : SimilitudeUnitOutside D g)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (y : AdelicGroupPoints k H) (hy : IsSimilitudeAdelicNormClass j τ l g y)
    (P : SimilitudeFiniteComponent D D.v₀) :
    ∃ T : SimilitudeIsolatingTests D g,
      T.U.localMeasure D.v₀ = P.baseMeasure ∧ T.W.localMeasure D.v₀ = P.upperMeasure ∧
      T.f.atFinite D.v₀ = P.f ∧ T.φ.atFinite D.v₀ = P.φ := by
  choose A ha using choose_component D g U hg y hy P
  have h₀ : A D.v₀ = P := (ha D.v₀).1 rfl
  have h₁ := (ha D.v₁).2.1 rfl
  have hu (v : V) (hv : v ∉ U.S) := (ha v).2.2.1 hv
  let B := SimilitudeTensorLevel.ofProduct (G := Gsim) U.S U.K U.compact
    U.compactProduct U.openProduct (fun v => (A v).baseMeasure) (fun v => (A v).haar)
    (fun v hv => (hu v hv).1)
  let C := SimilitudeTensorLevel.ofProduct (G := H) U.S U.J U.compact'
    U.compactProduct' U.openProduct' (fun v => (A v).upperMeasure) (fun v => (A v).haar')
    (fun v hv => (hu v hv).2.1)
  let Z : SimilitudeFiniteOutsideTests D g :=
    ⟨U.S, U.retained, B, C, h₁.1, h₁.2, U.stable, fun v => (A v).f, fun v => (A v).φ,
      fun v hv => (hu v hv).2.2.1, fun v hv => (hu v hv).2.2.2, fun v => (ha v).2.2.2⟩
  obtain ⟨T, hb, hc, hf, hφ⟩ := Z.exists_isolating D g hg y hy
  refine ⟨T, (congrFun hb D.v₀).trans ?_, (congrFun hc D.v₀).trans ?_, hf.trans ?_, hφ.trans ?_⟩
  · exact congrArg SimilitudeFiniteComponent.baseMeasure h₀
  · exact congrArg SimilitudeFiniteComponent.upperMeasure h₀
  · exact congrArg SimilitudeFiniteComponent.f h₀
  · exact congrArg SimilitudeFiniteComponent.φ h₀

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- The unit condition concerns only rational norms. Once it
holds, the prescribed components may be transported by the realization charts. -/
theorem similitudeIsolatingTestsExist_of_unitOutside [IsTotallyReal L]
    (C : SimilitudeRealizationCharts D E)
    (hu : ∀ (g : RationalGroupPoints k Gsim) (δ : RationalGroupPoints k H),
      IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g) →
      IsSimilitudeStableNorm (k := k) (F := k) j τ l g δ →
      IsSimilitudeAdelicNormClass j τ l g (rationalNormOne k H δ) →
      Nonempty (SimilitudeUnitOutside D g)) : SimilitudeIsolatingTestsExist D E C := by
  unfold SimilitudeIsolatingTestsExist
  intro Q _ _ _ f φ _ g δ hg hδ hy
  obtain ⟨U⟩ := hu g δ hg hδ hy
  let P : SimilitudeFiniteComponent D D.v₀ :=
    ⟨Q.baseHaar, Q.upperHaar,
      by unfold SimilitudeRealizedLocalComparison.baseHaar; infer_instance,
      by unfold SimilitudeRealizedLocalComparison.upperHaar; infer_instance,
      Langlands.Hecke.TestFunction.pullback Q.base.symm.toHomeomorph f,
      Langlands.Hecke.TestFunction.pullback Q.upper.symm.toHomeomorph φ⟩
  obtain ⟨T, hb, hc, hf, hφ⟩ := U.isolate D g hg _ hy P
  refine ⟨T, hb.symm, hc.symm, ?_, ?_⟩
  · rw [hf]
    exact funext fun x => congrArg f (Q.base.symm_apply_apply x)
  · rw [hφ]
    exact funext fun x => congrArg φ (Q.upper.symm_apply_apply x)

end Langlands.BaseChange.Unitary
