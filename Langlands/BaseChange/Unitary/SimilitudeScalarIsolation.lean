import Langlands.BaseChange.Unitary.SimilitudeFixedRealCharts
import Langlands.BaseChange.Unitary.SimilitudeIsolatingTestsExistProof

/-! # Isolating tests that retain the scalar transfer identity -/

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
local notation "Gv" => PlaceGroupPoints k Gsim (Sum.inr D.v₁)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr D.v₁)
local notation "P" => placeCompletion k (Sum.inr D.v₁)
set_option quotPrecheck false in
local notation "θ" => GroupScheme.affinePointsTarget H (τ).asIso.hom P

private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L Gsim
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L Gsim
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L Gsim
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L Gsim).X
private local instance : IsTopologicalGroup Hv := (H).affinePointsIsTopologicalGroup P
private local instance : LocallyCompactSpace Hv := (H).affinePointsLocallyCompactSpace P
private local instance : T2Space Hv := (H).affinePointsT2Space P

open private similitudeRealCentralAverage from Langlands.BaseChange.Unitary.SimilitudeRationalClasses

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _
private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

local notation "V" => Langlands.Global.FinitePlace k
local notation "gAt[" v ", " g "]" => atPlace k Gsim (.inr v) (rational k Gsim g)
local notation "twistAt[" v "]" =>
  GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))

private local instance : DecidableEq V := Classical.decEq _

/-- The two real factors satisfy scalar transfer in charts with the specified
real coordinates and compatibility with the final tensor levels. -/
def SimilitudeIsolatingTests.HasScalarTransfer {g : RationalGroupPoints k Gsim}
    (A : SimilitudeIsolatingTests D g) : Prop :=
  ∃ a : SimilitudeGlobalArchimedeanCharts D, FixedRealCharts D A.U A.W a ∧
    SimilitudeScalarTransfer a A.f.arch A.φ.arch

section Positive
open Langlands.Analysis
open private exists_positive_selfConvolution from Langlands.BaseChange.Unitary.SimilitudePositiveRealMatch
open Langlands.QuotientIntegration
open private isOpenQuotientMap_of_surj integral_selfConvolution_pushforward from
  Langlands.BaseChange.Unitary.SimilitudeScalarTestPair
open private integral_chartTensor_norm from Langlands.BaseChange.Unitary.SimilitudeMatchingArchimedeanTests
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "I" => NumberField.InfinitePlace k
local notation "Scalars" => SimilitudeArchScalars I
local notation "Gsim∞" => InfiniteAdelicGroupPoints k Gsim

variable {S : Finset (Langlands.Global.FinitePlace k)}

local notation "BaseLevel" => SimilitudeArchimedeanChart.AtLevel
  (k := k) («G» := Gsim) (i := iG) («I» := I) (n := n) («S» := S)
local notation "ExtensionLevel" => SimilitudeArchimedeanChart.AtLevel
  (k := k) («G» := H) (i := iH) («I» := I × Fin l) (n := n) («S» := S)

/-- Replace only the real components by matched tests, making the base scalar
test positive at a chosen point while keeping both convolution presentations. -/
private theorem positive_transfer
    {U : SimilitudeTensorLevel k Gsim S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (ha : BaseLevel a.base U) (ha' : ExtensionLevel a.extension W)
    (f : SimilitudeTensorTest k Gsim U) (φ : SimilitudeTensorTest k H W) (x : Gsim∞) :
    ∃ (f' : SimilitudeTensorTest k Gsim U) (φ' : SimilitudeTensorTest k H W),
      f'.atFinite = f.atFinite ∧ φ'.atFinite = φ.atFinite ∧
      SimilitudeArchimedeanMatch D a f' φ' ∧ SimilitudePositiveRealFactor a.base x f'.arch ∧
      SimilitudeScalarTransfer a f'.arch φ'.arch := by
  let := a.base.measureScalarHaar
  let := a.extension.measureScalarHaar
  let : NeZero l := ⟨D.cyclic.pos.ne'⟩
  let N := similitudeArchScalarNormHom I l
  have hN := similitudeArchScalarNormHom_surjective I (l := l)
  obtain ⟨Q, hsurj, hQ⟩ := exists_haarTestPushforward N a.extension.measureScalar a.base.measureScalar
    (isOpenQuotientMap_of_surj N hN).isOpenMap hN
  obtain ⟨u, hu, hx⟩ := exists_positive_selfConvolution a.base.measureScalar (a.base.coordinates x).1
  obtain ⟨u', he⟩ := hsurj u
  have hp (q : C(Scalars, ℂ)) : (∫ y, u' y * q (N y) ∂a.extension.measureScalar) =
      ∫ y, u y * q y ∂a.base.measureScalar := by rw [← hQ u' q, he]
  let h := compactlySupportedMulConvolution a.base.measureScalar u u
  let h' := compactlySupportedMulConvolution a.extension.measureScalar u' u'
  let p := SimilitudeArchimedeanSector.trivial I n
  let p' := p.repeatTypes (l := l) 1
  let f' := f.withArchSelfConvolution (similitudeChartTensor a.base h p)
    (similitudeChartTensor a.base u p) (similitudeChartTensor_selfConvolution a.base ha u p)
  let φ' := φ.withArchSelfConvolution (similitudeChartTensor a.extension h' p')
    (similitudeChartTensor a.extension u' p') (similitudeChartTensor_selfConvolution a.extension ha' u' p')
  refine ⟨f', φ', rfl, rfl, ?_, ?_, ?_⟩
  · intro q _
    exact integral_chartTensor_norm D a ha ha' h h' p 1
      (fun r => (integral_selfConvolution_pushforward N u' u hp r).symm) q
  · have hf (y : Gsim∞) : f'.arch y = h (a.base.coordinates y).1 := by
      change similitudeChartTensor a.base h (SimilitudeArchimedeanSector.trivial I n) y = _
      rw [similitudeChartTensor_apply, SimilitudeArchimedeanSector.trivial_compactProjector, mul_one]
    exact ⟨fun y z hy => by rw [hf, hf, hy], fun y => by rw [hf]; exact hu _, by rw [hf]; exact hx⟩
  · exact ⟨p, h, h', rfl, rfl, fun r => (integral_selfConvolution_pushforward N u' u hp r).symm⟩

end Positive

private theorem outside_transfer (g : RationalGroupPoints k Gsim)
    (A : SimilitudeFiniteOutsideTests D g) :
    ∃ T : SimilitudeOutsideTests D g, T.U.localMeasure = A.U.localMeasure ∧
      T.W.localMeasure = A.W.localMeasure ∧ T.f.atFinite = A.b ∧ T.φ.atFinite = A.b' ∧
      FixedRealCharts D T.U T.W T.charts ∧ SimilitudeScalarTransfer T.charts T.f.arch T.φ.arch := by
  have hτ : τ ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
  obtain ⟨J, hJ, he, _, f, _, hb⟩ := similitudeRefinedTensor A.U (fun _ => MonoidHom.id _)
    0 A.b (fun _ => continuous_id) 1 Nat.one_pos (fun _ _ => rfl) (fun _ _ => Subgroup.map_id _)
    ⟨0, 0, 0, fun x => by simp⟩ A.unit
  obtain ⟨K, hK, he', hstable, φ, _, hb'⟩ := similitudeRefinedTensor_of_aut A.W 0 A.b'
    τ l D.cyclic.pos hτ A.stable ⟨0, 0, 0, fun x => by simp⟩ A.unit'
  obtain ⟨a, hfixed⟩ := exists_fixedRealCharts D
    (A.U.shrink J hJ he) (A.W.shrink K hK he')
  obtain ⟨f', φ', hf, hφ, hmatch, hp, hs⟩ := positive_transfer D a hfixed.lower hfixed.upper f φ
    (infinite k Gsim (rational k Gsim g))
  have : Nontrivial B := nontrivial_of_ne _ _
    (D.basis.ne_zero ⟨0, by have := D.rank_pos; positivity⟩)
  let : IsClosedImmersion (iG).hom.hom.left :=
    Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isClosedSubgroup
      D.basis D.involution.involution
  refine ⟨⟨A.S, A.retained, A.U.shrink J hJ he, A.W.shrink K hK he',
    A.haar, A.haar', fun v _ => hstable v,
    f', φ', a, hmatch, fun m => hp.value_ne_zero m, ?_⟩, rfl, rfl, hf.trans hb, hφ.trans hb', hfixed, hs⟩
  intro v hv
  obtain ⟨m, m', hm, hn⟩ := A.outside v hv
  refine ⟨m, m', ?_, ?_⟩
  · rw [hf, hφ, hb, hb']
    exact hm
  · intro h r
    unfold similitudeFiniteStableFactor
    rw [hf, hb]
    exact hn h r

/-- Insert matched bumps into the outside tensors and refine the retained
levels. All ambient measures and all components away from the stabilizer persist. -/
private theorem isolate_transfer (g : RationalGroupPoints k Gsim)
    (A : SimilitudeOutsideTests D g) (ha : FixedRealCharts D A.U A.W A.charts)
    (hs₀ : SimilitudeScalarTransfer A.charts A.f.arch A.φ.arch)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (u : Hv) (hu : IsSimilitudeStableNorm j τ l gAt[D.v₁, g] u) :
    ∃ T : SimilitudeIsolatingTests D g,
      T.U.localMeasure = A.U.localMeasure ∧ T.W.localMeasure = A.W.localMeasure ∧
      T.HasScalarTransfer D ∧
      ∀ v, v ≠ D.v₁ → T.f.atFinite v = A.f.atFinite v ∧ T.φ.atFinite v = A.φ.atFinite v := by
  classical
  let d := similitudeBaseTraceNormalization D
  let d' := similitudeRestrictedTraceNormalization D
  have hv := A.retained.2.1
  obtain ⟨m, m', b, b', hm, hc, hs, ho, ht⟩ := exists_similitudeIsolatingBumps D hv A.U A.W d d'
    A.f.arch A.φ.arch A.f.atFinite A.φ.atFinite g u hg hu
  have hτ : τ ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
  obtain ⟨J, hJ, he, _, f, hf, hb⟩ := similitudeRefinedTensor A.U (fun _ => MonoidHom.id _)
    A.f.arch (Function.update A.f.atFinite D.v₁ b) (fun _ => continuous_id) 1 Nat.one_pos
    (fun _ _ => rfl) (fun _ _ => Subgroup.map_id _) A.f.archConvolutions (by
      intro w hw z
      rw [Function.update_of_ne (show w ≠ D.v₁ from fun h => hw (h ▸ hv))]
      exact A.f.unitAway w hw z)
  obtain ⟨K, hK, he', hstable, φ, hφ, hb'⟩ := similitudeRefinedTensor_of_aut A.W A.φ.arch
    (Function.update A.φ.atFinite D.v₁ b') τ l D.cyclic.pos hτ A.stable A.φ.archConvolutions (by
      intro w hw z
      rw [Function.update_of_ne (show w ≠ D.v₁ from fun h => hw (h ▸ hv))]
      exact A.φ.unitAway w hw z)
  have hf₁ : f.atFinite D.v₁ = b := by rw [hb, Function.update_self]
  have hφ₁ : φ.atFinite D.v₁ = b' := by rw [hb', Function.update_self]
  have heq (v : V) (hne : v ≠ D.v₁) :
      f.atFinite v = A.f.atFinite v ∧ φ.atFinite v = A.φ.atFinite v := by
    rw [hb, hb', Function.update_of_ne hne, Function.update_of_ne hne]
    exact ⟨rfl, rfl⟩
  have hall (v : V) :
      ∃ (mu : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (A.U.localMeasure v))
        (nu : SimilitudeLocalOrbitalMeasures twistAt[v] (A.W.localMeasure v)),
        SimilitudeLocalTestsMatch iG j τ l v mu nu (decide (v = D.v₁)) (f.atFinite v) (φ.atFinite v)
          (decide (true = false ∨ v ≠ D.v₀)) ∧
        (v ≠ D.v₀ → ∀ r : SimilitudeFibreRepresentatives (MonoidHom.id _)
          (SimilitudeStablyConjugate gAt[v, g]), (∑ i, mu.value (f.atFinite v) (r.point i)) ≠ 0) := by
    by_cases h : v = D.v₁
    · subst v
      rw [A.haar, A.haar', hf₁, hφ₁]
      simp only [decide_true, Bool.true_eq_false, false_or, decide_eq_true D.stabilizer_ne]
      refine ⟨m, m', hm, fun _ r => ?_⟩
      rw [hs r]; exact one_ne_zero
    · rw [(heq v h).1, (heq v h).2]
      simp only [decide_eq_false h, Bool.true_eq_false, false_or]
      exact A.outside v h
  choose mu nu hmu using hall
  let t : SimilitudeGlobalFiniteMatch D f φ true :=
    ⟨A.retained, hstable, mu, nu, fun v => (hmu v).1, by rw [hf₁, hφ₁]; exact hc⟩
  refine ⟨⟨d, d', similitudeTwistNormalization_of_traceNormalization D d',
    similitudeDiagonalHaarComparison D d d', A.S, _, _, f, φ, t, A.charts, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, ?_, heq⟩
  · intro q hq
    rw [hf, hφ]
    exact A.archMatch q hq
  · exact ho _ f (fun w _ => hJ w) hf (fun w _ h => (heq w h).1) (by rw [hf₁])
  · exact ht _ φ (fun w _ => hK w) hφ (fun w _ h => (heq w h).2) (by rw [hφ₁])
  · intro r
    rw [hf]
    exact A.realNonzero r
  · exact fun v => (hmu v).2
  · obtain ⟨a, hfix⟩ := exists_fixedRealCharts D (A.U.shrink J hJ he) (A.W.shrink K hK he')
    refine ⟨a, hfix, ?_⟩
    change SimilitudeScalarTransfer a f.arch φ.arch
    rw [hf, hφ]
    exact ha.transfer D A.U A.W hfix rfl rfl hs₀

local notation "Y[" v "]" => PlaceGroupPoints k H (Sum.inr v)
private local instance (v : V) : IsTopologicalGroup Y[v] :=
  (H).affinePointsIsTopologicalGroup (placeCompletion k (.inr v))
private local instance (v : V) : LocallyCompactSpace Y[v] :=
  (H).affinePointsLocallyCompactSpace (placeCompletion k (.inr v))
private local instance (v : V) : T2Space Y[v] :=
  (H).affinePointsT2Space (placeCompletion k (.inr v))
open private choose_component from Langlands.BaseChange.Unitary.SimilitudeUnitOutside
/-- Isolating tests with the prescribed local component and measures. -/
private theorem unit_transfer (g : RationalGroupPoints k Gsim)
    (U : SimilitudeUnitOutside D g)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (y : AdelicGroupPoints k H) (hy : IsSimilitudeAdelicNormClass j τ l g y)
    (component : SimilitudeFiniteComponent D D.v₀) :
    ∃ T : SimilitudeIsolatingTests D g,
      T.U.localMeasure D.v₀ = component.baseMeasure ∧ T.W.localMeasure D.v₀ = component.upperMeasure ∧
      T.f.atFinite D.v₀ = component.f ∧ T.φ.atFinite D.v₀ = component.φ ∧ T.HasScalarTransfer D := by
  choose A ha using choose_component D g U hg y hy component
  have h₀ : A D.v₀ = component := (ha D.v₀).1 rfl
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
  obtain ⟨O, ho, ho', hf, hφ, hfix, hs⟩ := outside_transfer D g Z
  obtain ⟨T, ht, ht', htrans, hab⟩ := isolate_transfer D g O hfix hs hg _ (hy.2 D.v₁)
  obtain ⟨hb, hc⟩ := hab D.v₀ D.stabilizer_ne.symm
  refine ⟨T, (congrFun (ht.trans ho) D.v₀).trans ?_, (congrFun (ht'.trans ho') D.v₀).trans ?_,
    ?_, ?_, htrans⟩
  · exact congrArg SimilitudeFiniteComponent.baseMeasure h₀
  · exact congrArg SimilitudeFiniteComponent.upperMeasure h₀
  · rw [hb, hf]
    exact congrArg SimilitudeFiniteComponent.f h₀
  · rw [hc, hφ]
    exact congrArg SimilitudeFiniteComponent.φ h₀

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- Prescribed finite components and an adelic norm lift admit isolating tests
whose real components retain scalar transfer through the level refinements. -/
theorem exists_scalarIsolation [IsTotallyReal L] (C : SimilitudeRealizationCharts D E)
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G)
    (g : RationalGroupPoints k Gsim)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (y : AdelicGroupPoints k H) (hy : IsSimilitudeAdelicNormClass j τ l g y) :
    let Q := C.comparison D E
    ∃ T : SimilitudeIsolatingTests D g,
      Q.baseHaar = T.U.localMeasure D.v₀ ∧ Q.upperHaar = T.W.localMeasure D.v₀ ∧
      T.f.atFinite D.v₀ ∘ Q.base = ⇑f ∧ T.φ.atFinite D.v₀ ∘ Q.upper = ⇑φ ∧ T.HasScalarTransfer D := by
  intro Q
  obtain ⟨Z⟩ := nonempty_similitudeCofiniteUnits D
  obtain ⟨U⟩ := Z.unitOutside D g
  let component : SimilitudeFiniteComponent D D.v₀ :=
    ⟨Q.baseHaar, Q.upperHaar,
      by unfold SimilitudeRealizedLocalComparison.baseHaar; infer_instance,
      by unfold SimilitudeRealizedLocalComparison.upperHaar; infer_instance,
      Langlands.Hecke.TestFunction.pullback Q.base.symm.toHomeomorph f,
      Langlands.Hecke.TestFunction.pullback Q.upper.symm.toHomeomorph φ⟩
  obtain ⟨T, hb, hc, hf, hφ, hs⟩ := unit_transfer D g U hg _ hy component
  refine ⟨T, hb.symm, hc.symm, ?_, ?_, hs⟩
  · rw [hf]
    exact funext fun x => congrArg f (Q.base.symm_apply_apply x)
  · rw [hφ]
    exact funext fun x => congrArg φ (Q.upper.symm_apply_apply x)

end Langlands.BaseChange.Unitary
