import Langlands.BaseChange.Unitary.SimilitudeFiniteNormalization
import Langlands.BaseChange.Unitary.SimilitudeRegularParameter
import Langlands.BaseChange.Unitary.SimilitudeLocalMatchScalingProof
import Langlands.BaseChange.Unitary.SimilitudeUnitStableSumProof

/-! Simultaneous normalization away from any sufficiently large finite set. -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Global.PositiveRealTorus Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped BigOperators CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "V" => Langlands.Global.FinitePlace k
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

private local instance : DecidableEq V := Classical.decEq _

private theorem normalize_sum {r : ℕ} (a b : Fin r → ℂ) (c : ℝ≥0) (hc : 0 < c)
    (ha : ∑ s, a s = (c : ℂ)) (hb : ∀ s, b s = c⁻¹ • a s) : ∑ s, b s = 1 := by
  have h : (c : ℂ) = c • (1 : ℂ) := by rw [NNReal.smul_def, Complex.real_smul, mul_one]
  simp_rw [hb, ← Finset.smul_sum, ha, h, inv_smul_smul₀ hc.ne']

/-- Retain the supplied local data on the enlarged set and normalize both
stable sums elsewhere using the common positive value. -/
theorem similitudeFiniteNormalization : SimilitudeFiniteNormalization D := by
  classical
  intro d S U W f φ away t g hg
  let gAt := fun v : V => atPlace k G (.inr v) (rational k G g)
  let twistAt := fun v : V =>
    GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))
  have hmatch (v : V) := (t.matching v (gAt v)
    (isSimilitudeRegularAt_of_rational g iG D.v₁ v hg)).2.2
  choose a b hab using hmatch
  let F := fun (v : V) (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v)) =>
    ∑ s, m.value (f.atFinite v) ((a v).point s)
  let P := fun (v : V) (m : SimilitudeLocalOrbitalMeasures (twistAt v) (W.localMeasure v)) =>
    ∑ s, m.value (φ.atFinite v) ((b v).point s)
  have he (v : V) (hv : v ≠ D.v₀) : F v (t.baseMeasures v) = P v (t.twistedMeasures v) :=
    (hab v).1 (decide_eq_true (Or.inr hv))
  have hp := (similitudeUnitStableSum k G U).2 iG d f g
  have hbad := Filter.eventually_cofinite.mp hp
  let R₀ := S ∪ hbad.toFinset
  refine ⟨a, b, R₀, Finset.subset_union_left, ?_⟩
  intro R hR
  have hex (v : V) : ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v))
      (m' : SimilitudeLocalOrbitalMeasures (twistAt v) (W.localMeasure v)),
      SimilitudeLocalTestsMatch iG j τ l v m m' (decide (v = D.v₁)) (f.atFinite v) (φ.atFinite v)
        (decide (away = false ∨ v ≠ D.v₀)) ∧
      (v ∈ R → m = t.baseMeasures v ∧ m' = t.twistedMeasures v) ∧
      (v ≠ D.v₀ → F v m = P v m') ∧ (v ∉ R → F v m = 1 ∧ P v m' = 1) := by
    by_cases hv : v ∈ R
    · exact ⟨_, _, t.matching v, fun _ => ⟨rfl, rfl⟩, he v, fun h => (h hv).elim⟩
    have hne : v ≠ D.v₀ := fun h => hv (hR (Finset.mem_union_left _ (h.symm ▸ t.retained.1)))
    have hh : v ∉ hbad.toFinset := fun h => hv (hR (Finset.mem_union_right _ h))
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hh
    obtain ⟨c, hc, hsum⟩ := hh (t.baseMeasures v) (a v)
    obtain ⟨m, m', hm, hm₁, hm₂⟩ := similitudeLocalMatchScaling iG j τ l v _ _ _ _ _ _
      (t.matching v) c hc
    have hb : F v m = 1 := normalize_sum _ _ c hc hsum (fun s => (hm₁ ((a v).point s)).2.2)
    have hu : P v m' = 1 := normalize_sum _ _ c hc ((he v hne).symm.trans hsum)
      (fun s => (hm₂ ((b v).point s)).2.2)
    exact ⟨m, m', hm, fun h => (hv h).elim, fun _ => hb.trans hu.symm, fun _ => ⟨hb, hu⟩⟩
  choose m m' hm using hex
  exact ⟨⟨t.retained, t.generatorLevel, m, m', fun v => (hm v).1, t.cutoff⟩,
    fun v => (hm v).2.1, fun v => (hm v).2.2.1, fun v => (hm v).2.2.2⟩

end Global

end Langlands.BaseChange.Unitary
