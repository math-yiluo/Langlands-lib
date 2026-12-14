import Langlands.BaseChange.Unitary.SimilitudeElementarySpecialization
import Langlands.BaseChange.Unitary.SimilitudeTestVariation

/-! # Matched global tests by substitution at the prescribed place -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Global Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Shimura.AlgebraInvolution.SchemeModel
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary


variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  {D : SimilitudeStableBaseChangeGlobalDatum k M L B n l}
  {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n} (C : SimilitudeRealizationCharts D E)

local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
private local instance : IsAffine (G₁).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G₀
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G₀).X
private local instance : LocallyOfFiniteType (G₁).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G₀
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G₀
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G₀).X

open scoped Classical CompactlySupported
open Langlands.Global.AdelicGroupPoints
local notation "R" => C.comparison D E
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

namespace SimilitudeIsolatingTests
variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (A : SimilitudeIsolatingTests D g)

/-- Insert a matrix test into the ordinary adelic tensor. -/
def varyBase (f : SchwartzBruhat E.base.G) : C_c(AdelicGroupPoints k G₀, ℂ) :=
  A.f.vary A.finiteMatch.retained.1 (Hecke.TestFunction.pullback (R).base.symm.toHomeomorph f)

/-- Insert a matrix test into the upper adelic tensor. -/
def varyUpper (φ : SchwartzBruhat E.upper.G) : C_c(AdelicGroupPoints k G₁, ℂ) :=
  A.φ.vary A.finiteMatch.retained.1 (Hecke.TestFunction.pullback (R).upper.symm.toHomeomorph φ)

theorem varyBase_self (f : SchwartzBruhat E.base.G)
    (hf : A.f.atFinite D.v₀ ∘ (R).base = ⇑f) : A.varyBase C f = A.f.global := by
  have he : Hecke.TestFunction.pullback (R).base.symm.toHomeomorph f = A.f.atFinite D.v₀ := by
    ext x
    obtain ⟨y, rfl⟩ := (R).base.surjective x
    exact (congrArg f ((R).base.symm_apply_apply y)).trans (congrFun hf y).symm
  rw [varyBase, he, SimilitudeTensorTest.vary_self]

theorem varyUpper_self (φ : SchwartzBruhat E.upper.G)
    (hφ : A.φ.atFinite D.v₀ ∘ (R).upper = ⇑φ) : A.varyUpper C φ = A.φ.global := by
  have he : Hecke.TestFunction.pullback (R).upper.symm.toHomeomorph φ = A.φ.atFinite D.v₀ := by
    ext x
    obtain ⟨y, rfl⟩ := (R).upper.surjective x
    exact (congrArg φ ((R).upper.symm_apply_apply y)).trans (congrFun hφ y).symm
  rw [varyUpper, he, SimilitudeTensorTest.vary_self]

/-- Realize a matched pair by fully matched adelic tensors, allowing refinement
of retained levels and keeping both infinite components and all measures. -/
theorem matched_variation
    (hm : (R).baseHaar = A.U.localMeasure D.v₀) (hm' : (R).upperHaar = A.W.localMeasure D.v₀)
    {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G} (h : RegularStableMatching E f φ) :
    ∃ (U : SimilitudeTensorLevel k G₀ A.S) (W : SimilitudeTensorLevel k G₁ A.S)
      (u : SimilitudeTensorTest k G₀ U) (w : SimilitudeTensorTest k G₁ W),
      Nonempty (SimilitudeGlobalFiniteMatch D u w) ∧ SimilitudeArchimedeanMatch D A.charts u w ∧
      A.varyBase C f = u.global ∧ A.varyUpper C φ = w.global ∧
      U.localMeasure = A.U.localMeasure ∧ W.localMeasure = A.W.localMeasure ∧
      U.infiniteMeasure = A.U.infiniteMeasure ∧ W.infiniteMeasure = A.W.infiniteMeasure ∧
      u.arch = A.f.arch ∧ w.arch = A.φ.arch := by
  let b := Hecke.TestFunction.pullback (R).base.symm.toHomeomorph f
  let c := Hecke.TestFunction.pullback (R).upper.symm.toHomeomorph φ
  have hb : b ∘ (R).base = ⇑f := funext fun x => congrArg f ((R).base.symm_apply_apply x)
  have hc : c ∘ (R).upper = ⇑φ := funext fun x => congrArg φ ((R).upper.symm_apply_apply x)
  have hv := A.finiteMatch.retained.1
  have hτ : τ₀ ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
  obtain ⟨J, hJ, he, _, u, ha, hu⟩ := similitudeRefinedTensor A.U (fun _ => MonoidHom.id _)
    A.f.arch (Function.update A.f.atFinite D.v₀ b) (fun _ => continuous_id) 1 Nat.one_pos
    (fun _ _ => rfl) (fun _ _ => Subgroup.map_id _) A.f.archConvolutions (by
      intro v hvs z
      rw [Function.update_of_ne (show v ≠ D.v₀ from fun h => hvs (h ▸ hv))]
      exact A.f.unitAway v hvs z)
  obtain ⟨K, hK, he', hstable, w, ha', hw⟩ := similitudeRefinedTensor_of_aut A.W A.φ.arch
    (Function.update A.φ.atFinite D.v₀ c) τ₀ l D.cyclic.pos hτ
    (fun v _ => A.finiteMatch.generatorLevel v) A.φ.archConvolutions (by
      intro v hvs z
      rw [Function.update_of_ne (show v ≠ D.v₀ from fun h => hvs (h ▸ hv))]
      exact A.φ.unitAway v hvs z)
  refine ⟨_, _, u, w, ⟨⟨A.finiteMatch.retained, hstable, A.finiteMatch.baseMeasures,
    A.finiteMatch.twistedMeasures, ?_, ?_⟩⟩, ?_, A.f.vary_eq hv u b he ha hu,
    A.φ.vary_eq hv w c he' ha' hw, rfl, rfl, rfl, rfl, ha, ha'⟩
  · intro v
    rw [hu, hw]
    by_cases h0 : v = D.v₀
    · subst v
      simp only [Function.update_self, decide_eq_false D.stabilizer_ne.symm, true_or,
        decide_true]
      exact C.localMatch A hm hm' h hb hc
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      simpa only [decide_eq_true (Or.inr h0 : true = false ∨ v ≠ D.v₀), true_or, decide_true]
        using! A.finiteMatch.matching v
  · rw [hu, hw, Function.update_of_ne D.stabilizer_ne, Function.update_of_ne D.stabilizer_ne]
    exact A.finiteMatch.cutoff
  · intro q hq
    rw [ha, ha']
    exact A.archMatch q hq

/-- The full trace comparison specializes to any regularly matched pair. -/
theorem trace_variation (hTrace : SimilitudeStableBaseChangeTraceComparison D)
    (hm : (R).baseHaar = A.U.localMeasure D.v₀) (hm' : (R).upperHaar = A.W.localMeasure D.v₀)
    {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G} (h : RegularStableMatching E f φ) :
    SimilitudeTracePairIdentity D A.d A.d' A.σ (A.varyBase C f) (A.varyUpper C φ) := by
  obtain ⟨U, W, u, w, hfin, harch, hu, hw, _⟩ := A.matched_variation C hm hm' h
  rw [hu, hw]
  exact hTrace.2 A.d A.d' A.σ A.diagonal A.S U W u w A.charts hfin harch

end SimilitudeIsolatingTests
end Langlands.BaseChange.Unitary
