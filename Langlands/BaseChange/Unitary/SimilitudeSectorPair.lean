import Langlands.BaseChange.Unitary.SimilitudeSectorIdentity
import Langlands.BaseChange.Unitary.SimilitudeMatchingArchimedeanTests
import Langlands.BaseChange.Unitary.SimilitudeGlobalTestsOfBumps

/-! # Projected trace identities for the finite factors of isolating tests -/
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

open SimilitudeTensorTest Langlands.Hecke.TestFunction
local notation "i₀" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis D.involution.involution
local notation "I₀" => NumberField.InfinitePlace k

/-- The two projected tests, keeping all finite factors and carrying the actual
trace equation. For a character outside the image of pullback the lower action vanishes. -/
structure SectorPair (a : SimilitudeGlobalArchimedeanCharts D)
    (p : SimilitudeArchimedeanSector I₀ n) (χ : SimilitudeArchScalarTorus (I₀ × Fin l) →ₜ* Circle) where
  lower : SimilitudeTensorTest k G₀ A.U
  upper : SimilitudeTensorTest k G₁ A.W
  lowerFinite : lower.atFinite = A.f.atFinite
  upperFinite : upper.atFinite = A.φ.atFinite
  upperProjection : IsSimilitudeArchimedeanProjection a.extension (p.repeatTypes χ) upper.arch
  lowerProjection : ∀ ζ : SimilitudeArchScalarTorus I₀ →ₜ* Circle, χ = ζ.comp a.torusNorm →
    IsSimilitudeArchimedeanProjection a.base { p with character := ζ } lower.arch
  lowerZero : (¬ ∃ ζ : SimilitudeArchScalarTorus I₀ →ₜ* Circle, χ = ζ.comp a.torusNorm) →
    similitudeIntegratedAction k G₀ i₀ A.d lower.global = 0
  identity : SimilitudeTracePairIdentity D A.d A.d' A.σ lower.global upper.global

private theorem trace_updated
    (hTrace : SimilitudeStableBaseChangeTraceComparison D)
    (hm : (R).baseHaar = A.U.localMeasure D.v₀) (hm' : (R).upperHaar = A.W.localMeasure D.v₀)
    (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G)
    (hU : RespectsLevel (R).base A.U JF.subgroup) (hW : RespectsLevel (R).upper A.W JL.subgroup)
    (a : SimilitudeGlobalArchimedeanCharts D)
    (u : SimilitudeTensorTest k G₀ A.U) (w : SimilitudeTensorTest k G₁ A.W)
    (hu : u.atFinite = A.f.atFinite) (hw : w.atFinite = A.φ.atFinite)
    (ha : SimilitudeArchimedeanMatch D a u w)
    {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G}
    (hf : f ∈ biInvariant JF.subgroup JF.subgroup) (hφ : φ ∈ biInvariant JL.subgroup JL.subgroup)
    (h : RegularStableMatching E f φ) :
    SimilitudeTracePairIdentity D A.d A.d' A.σ
      (u.vary A.finiteMatch.retained.1 (pullback (R).base.symm.toHomeomorph f))
      (w.vary A.finiteMatch.retained.1 (pullback (R).upper.symm.toHomeomorph φ)) := by
  have hv := A.finiteMatch.retained.1
  let b := pullback (R).base.symm.toHomeomorph f
  let c := pullback (R).upper.symm.toHomeomorph φ
  have hb : b ∘ (R).base = ⇑f := funext fun x => congrArg f ((R).base.symm_apply_apply x)
  have hc : c ∘ (R).upper = ⇑φ := funext fun x => congrArg φ ((R).upper.symm_apply_apply x)
  let u' := u.atLevelVariation (R).base hv JF.subgroup hU f hf
  let w' := w.atLevelVariation (R).upper hv JL.subgroup hW φ hφ
  have hu' : u'.atFinite = Function.update A.f.atFinite D.v₀ b := by rw [← hu]; rfl
  have hw' : w'.atFinite = Function.update A.φ.atFinite D.v₀ c := by rw [← hw]; rfl
  rw [← u.atLevelVariation_global (R).base hv JF.subgroup hU f hf,
    ← w.atLevelVariation_global (R).upper hv JL.subgroup hW φ hφ]
  refine hTrace.2 A.d A.d' A.σ A.diagonal A.S A.U A.W u' w' a
    ⟨⟨A.finiteMatch.retained, A.finiteMatch.generatorLevel, A.finiteMatch.baseMeasures,
      A.finiteMatch.twistedMeasures, ?_, ?_⟩⟩ ha
  · intro v
    rw [hu', hw']
    by_cases h0 : v = D.v₀
    · subst v
      simp only [Function.update_self, decide_eq_false D.stabilizer_ne.symm, true_or,
        decide_true]
      exact C.localMatch A hm hm' h hb hc
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      simpa only [decide_eq_true (Or.inr h0 : true = false ∨ v ≠ D.v₀), true_or, decide_true]
        using! A.finiteMatch.matching v
  · rw [hu', hw', Function.update_of_ne D.stabilizer_ne, Function.update_of_ne D.stabilizer_ne]
    exact A.finiteMatch.cutoff

/-- The elementary matching theorem and the full comparison for matched tests
supply the trace equation in every prescribed archimedean sector. -/
theorem exists_sectorPair
    (hTrace : SimilitudeStableBaseChangeTraceComparison D)
    (hm : (R).baseHaar = A.U.localMeasure D.v₀) (hm' : (R).upperHaar = A.W.localMeasure D.v₀)
    (hReplace : UnramifiedSimilitudeSphericalTraceReplacement.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E)
    (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G) (hσ : Continuous E.action)
    (levels : SimilitudeHyperspecialElementaryPairs E JF JL hσ)
    (hU : RespectsLevel (R).base A.U JF.subgroup) (hW : RespectsLevel (R).upper A.W JL.subgroup)
    (a : SimilitudeGlobalArchimedeanCharts D) (ha : a.base.AtLevel A.U) (ha' : a.extension.AtLevel A.W)
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G) (hnorm : IsNormPair E f φ)
    (hf : A.f.atFinite D.v₀ ∘ (R).base = ⇑f) (hφ : A.φ.atFinite D.v₀ ∘ (R).upper = ⇑φ)
    (p : SimilitudeArchimedeanSector I₀ n) (χ : SimilitudeArchScalarTorus (I₀ × Fin l) →ₜ* Circle) :
    Nonempty (A.SectorPair a p χ) := by
  let aReal := (IsTotallyReal.complexEmbedding_isReal
    (IsAlgClosed.lift : k →ₐ[ℚ] ℂ).toRingHom).embedding
  have hG : IsConnectedReductive G₀ :=
    connectedReductive_similitude_of_signature D.basis D.involution aReal (D.definite aReal)
  have hH : IsConnectedReductive G₁ := connectedReductive_unitWeil (L := L) G₀ hG
  obtain ⟨u, w, h, hu, hw, hmatch, hproj', hproj, harch, hzero⟩ :=
    exists_similitudeMatchingArchimedeanTests D a ha ha' A.f A.φ p χ
  refine ⟨⟨u, w, hu, hw, hproj', hproj, fun hχ =>
    similitudeIntegratedAction_eq_zero_of_scalar hG A.d a.base ha u h p harch (hzero hχ), ?_⟩⟩
  have hv := A.finiteMatch.retained.1
  have he : pullback (R).base.symm.toHomeomorph f = u.atFinite D.v₀ := by
    rw [hu]
    ext x
    obtain ⟨y, rfl⟩ := (R).base.surjective x
    exact (congrArg f ((R).base.symm_apply_apply y)).trans (congrFun hf y).symm
  have he' : pullback (R).upper.symm.toHomeomorph φ = w.atFinite D.v₀ := by
    rw [hw]
    ext x
    obtain ⟨y, rfl⟩ := (R).upper.surjective x
    exact (congrArg φ ((R).upper.symm_apply_apply y)).trans (congrFun hφ y).symm
  rw [← u.vary_self hv, ← w.vary_self hv, ← he, ← he']
  refine similitudeSectorIdentity (R) u w hv A.d A.d' A.σ hReplace JF JL hσ levels hU hW
    hG hH a ha ha' ?_ (p.repeatTypes χ) hproj' ?_ f φ hnorm
  · by_cases hχ : ∃ ζ : SimilitudeArchScalarTorus I₀ →ₜ* Circle, χ = ζ.comp a.torusNorm
    · obtain ⟨ζ, hζ⟩ := hχ
      exact Or.inl ⟨_, hproj ζ hζ⟩
    · right
      intro b hb
      rw [← u.atLevelVariation_global (R).base hv JF.subgroup hU b hb]
      exact similitudeIntegratedAction_eq_zero_of_scalar hG A.d a.base ha _ h p harch (hzero hχ)
  · intro r hr hoF hoL
    obtain ⟨_, _, hF, hL, hmPair⟩ := levels.2.2.2 r hr
    exact A.trace_updated C hTrace hm hm' JF JL hU hW a u w hu hw hmatch hF hL hmPair

end SimilitudeIsolatingTests
end Langlands.BaseChange.Unitary
