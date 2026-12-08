import Langlands.BaseChange.CyclicInductionCompositeRegularTransfer
import Langlands.BaseChange.CyclicInductionUnramifiedPlaceUnitMatching

/-! # Transfer of regular tests at finite places of a cyclic extension -/

noncomputable section

namespace Langlands.BaseChange

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.Global.AdelicFunctoriality.FiniteExtension Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands
open scoped NumberField TensorProduct FiniteExtension PlaceCompletion WithZero

universe u

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- At any finite place, a regularly supported lower test has a matching
Schwartz–Bruhat test on the completed upper algebra for Haar measure
giving the integral points mass one. -/
def CyclicInductionFinitePlaceRegularTransferStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K)
    (m l : ℕ), 0 < m →
    ∀ (b : Module.Basis (Fin l) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L →
    ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ l →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (l - 1)) * e₀ →
    letI : MeasurableSpace (GeneralLinear (m * l) (placeCompletion K (.inr v))) := borel _
    haveI : BorelSpace (GeneralLinear (m * l) (placeCompletion K (.inr v))) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v))) := borel _
    haveI : BorelSpace (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v))) := ⟨rfl⟩
    ∀ (μG : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v)))) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))) [μH.IsHaarMeasure],
      μH (localUnitSet K L m (.inr v)) = 1 →
    ∀ φ : SchwartzBruhat (GeneralLinear (m * l) (placeCompletion K (.inr v))), IsRegularSupported ⇑φ →
      ∃ f : SchwartzBruhat (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v))),
        AreWeightedTransferMatching (E := LocalBaseChangeAlgebra K L (.inr v))
          (algebraRestrictionEmbedding (show Module.Basis (Fin l) (placeCompletion K (.inr v))
            (LocalBaseChangeAlgebra K L (.inr v)) from b.baseChange (placeCompletion K (.inr v))) m)
          ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
          (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μG μH ⇑φ ⇑f

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cyclic coordinates turn the integral unit volume condition into
the normalized Levi Haar condition, so the composite regular transfer applies. -/
theorem cyclicInductionFinitePlaceRegularTransfer :
    CyclicInductionFinitePlaceRegularTransferStatement.{u} := by
  intro K L _ _ _ _ _ _ v m l hm b χ hχ hχnorm σ hσ e₀ he₀ hEig
  classical
  obtain ⟨w, p, q, τ, c, hl, hτ, hc, hc', hshift, hwrap, hint⟩ :=
    exists_localCyclicProductCoordinates K L v σ l hσ
  subst hl
  let F := v.adicCompletion K
  let A := LocalBaseChangeAlgebra K L (.inr v)
  let D := w.1.adicCompletion L
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  let : Algebra F D := (FiniteExtension.completionMap v w.1).toAlgebra
  let : ValuativeRel F := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField F := (CompletionPadic.topologicalData v).localField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let : ValuativeRel D := (CompletionPadic.topologicalData w.1).valuativeRel
  have : IsNonarchimedeanLocalField D := (CompletionPadic.topologicalData w.1).localField
  have : IsModuleTopology F D := isModuleTopology_adicCompletion w
  have : FiniteDimensional F D := hτ.1
  let : Algebra F A := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let B := cyclicInductionSplitBlockShape m (p + 1) hm
  let : MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F) := borel _
  let : MeasurableSpace (GeneralLinear m A) := borel _
  let : MeasurableSpace (B.Levi D) := borel _
  have : BorelSpace (GeneralLinear (m * ((p + 1) * q)) F) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear m A) := ⟨rfl⟩
  have : BorelSpace (B.Levi D) := ⟨rfl⟩
  intro μG _ μH _ hμH φ hreg
  let κ := cyclicInductionPlaceCharacter χ hχ (.inr v)
  obtain ⟨hgal, hgen⟩ := hσ.isGalois_and_zpowers
  let : IsGalois K L := hgal
  let : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, eq_top_iff.mpr (fun g _ => hgen g)⟩
  have hκ : κ.ker = LocalClassField.normSubgroup F D := by
    ext a
    have hn := SetLike.ext_iff.mp
      (HeckeCharacter.finiteComponent_ker_eq_localNorm v w.1 hχnorm) a
    have ha : Circle.toUnits (κ a) = χ.finiteComponent v a := Units.ext rfl
    have hinj : Function.Injective Circle.toUnits := fun _ _ h =>
      Circle.coe_injective (congrArg Units.val h)
    change κ a = 1 ↔ _
    rw [← hinj.eq_iff, ha, map_one]
    exact hn
  have hInt (x : D) : x ∈ w.1.adicCompletionIntegers L ↔ x ∈ (ValuativeRel.valuation D).integer := by
    rw [mem_adicCompletionIntegers]
    change Valued.v x ≤ 1 ↔ ValuativeRel.valuation D x ≤ 1
    simpa only [map_one] using
      (CompletionPadic.topologicalData_vle w.1 x 1).symm.trans
        ((ValuativeRel.valuation D).vle_iff_le (x := x) (y := 1))
  have hA (x : A) : x ∈ localIntegers K L v ↔
      ∀ i, c x i ∈ (ValuativeRel.valuation D).integer :=
    (hint x).trans (forall_congr' fun i => hInt (c x i))
  let eH := compositeBlockContinuousEquiv hm c hc hc'
  have hHaar : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
  have hH : μH.map (compositeBlockEquiv hm c) = orbitalDescentLeviHaar D B := by
    change μH.map eH = Measure.haarMeasure (leviIntegralCompacts D B)
    refine ((Measure.haarMeasure_eq_iff (leviIntegralCompacts D B) (μH.map eH)).mpr ?_).symm
    have heM : Measurable (⇑eH : GeneralLinear m A → B.Levi D) := eH.continuous.measurable
    rw [Measure.map_apply heM
      (leviIntegralCompacts D B).isCompact.isClosed.measurableSet]
    have he : ⇑eH = ⇑(compositeBlockEquiv hm c) :=
      funext (compositeBlockContinuousEquiv_apply hm c hc hc')
    rw [he, compositeBlockEquiv_preimage_leviIntegralCompacts hm c _ hA]
    exact hμH
  let e : A := (Algebra.TensorProduct.includeRight : L →ₐ[K] A) e₀
  have he : c e 0 ≠ 0 := by
    have hunit : IsUnit e :=
      (isUnit_iff_ne_zero.mpr he₀).map (Algebra.TensorProduct.includeRight : L →ₐ[K] A)
    exact (hunit.map ((Pi.evalRingHom (fun _ : Fin (p + 1) => D) 0).comp c.toRingHom)).ne_zero
  have hEig' : localGalois K L σ (.inr v) e = (-1) ^ (m * ((p + 1) * q - 1)) * e := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] A) (σ e₀) = _
    rw [hEig, map_mul, map_pow, map_neg, map_one]
  let bA : Module.Basis (Fin ((p + 1) * q)) F A := b.baseChange F
  obtain ⟨f, hf⟩ := cyclicInductionCompositeRegularTransfer F A D m p q hm
    (localGalois K L σ (.inr v)) τ (isCyclicAlgebra_localGalois K L σ _ (.inr v) hσ)
    hτ c hc hc' hshift hwrap bA κ hκ e he hEig' μG μH hH φ hreg
  have hAbs : ((LocalField.residueNormalizedAbsoluteValue F).toMonoidHom : F → ℝ) =
      cyclicInductionPlaceAbs (.inr v) := by
    funext x
    rw [cyclicInductionPlaceAbs_eq_normalizedAbs v, ← CompletionPadic.topologicalData_eq_canonicalTopologicalData v]
    exact (CompletionPadic.topologicalData v).residueNormalizedAbsoluteValue_eq_normalizedAbs x
  rw [hAbs] at hf
  exact ⟨f, hf⟩

end Langlands.BaseChange
