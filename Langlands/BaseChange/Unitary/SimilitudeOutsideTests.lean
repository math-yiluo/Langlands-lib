import Langlands.BaseChange.Unitary.SimilitudeRefinedTensor
import Langlands.BaseChange.Unitary.SimilitudeIsolatingBumps
import Langlands.BaseChange.Unitary.SimilitudeIsolatingTests
import Langlands.BaseChange.Unitary.SimilitudeTraceNormalizations

/-! # Isolating tests from matching outside components -/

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

/-- Outside factors for rational isolation. The tests at the stabilizing place
are arbitrary. Only the two ambient measures there are specified. -/
structure SimilitudeOutsideTests (g : RationalGroupPoints k Gsim) where
  S : Finset V
  retained : D.v₀ ∈ S ∧ D.v₁ ∈ S ∧ D.vD ∈ S
  U : SimilitudeTensorLevel k Gsim S
  W : SimilitudeTensorLevel k H S
  haar : U.localMeasure D.v₁ = Measure.haar
  haar' : W.localMeasure D.v₁ = Measure.haar
  stable : ∀ v ∉ S, (W.level v).toSubgroup.map twistAt[v] = (W.level v).toSubgroup
  f : SimilitudeTensorTest k Gsim U
  φ : SimilitudeTensorTest k H W
  charts : SimilitudeGlobalArchimedeanCharts D
  archMatch : SimilitudeArchimedeanMatch D charts f φ
  realNonzero : ∀ m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) U.infiniteMeasure,
    m.value (similitudeRealCentralAverage Gsim iG f.arch) (infinite k Gsim (rational k Gsim g)) ≠ 0
  outside : ∀ v, v ≠ D.v₁ →
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v))
      (m' : SimilitudeLocalOrbitalMeasures twistAt[v] (W.localMeasure v)),
      SimilitudeLocalTestsMatch iG j τ l v m m' false (f.atFinite v) (φ.atFinite v)
        (decide (v ≠ D.v₀)) ∧
      (v ≠ D.v₀ → ∀ r, similitudeFiniteStableFactor D f g v m r ≠ 0)

/-- Insert matched bumps into the outside tensors and refine the retained
levels. All ambient measures and all components away from the stabilizer persist. -/
theorem SimilitudeOutsideTests.exists_isolating (g : RationalGroupPoints k Gsim)
    (A : SimilitudeOutsideTests D g)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k Gsim g))
    (u : Hv) (hu : IsSimilitudeStableNorm j τ l gAt[D.v₁, g] u) :
    ∃ T : SimilitudeIsolatingTests D g,
      T.U.localMeasure = A.U.localMeasure ∧ T.W.localMeasure = A.W.localMeasure ∧
      T.f.arch = A.f.arch ∧ T.φ.arch = A.φ.arch ∧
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
    rfl, rfl, hf, hφ, heq⟩
  · intro q hq
    rw [hf, hφ]
    exact A.archMatch q hq
  · exact ho _ f (fun w _ => hJ w) hf (fun w _ h => (heq w h).1) (by rw [hf₁])
  · exact ht _ φ (fun w _ => hK w) hφ (fun w _ h => (heq w h).2) (by rw [hφ₁])
  · intro r
    rw [hf]
    exact A.realNonzero r
  · exact fun v => (hmu v).2

end Langlands.BaseChange.Unitary
