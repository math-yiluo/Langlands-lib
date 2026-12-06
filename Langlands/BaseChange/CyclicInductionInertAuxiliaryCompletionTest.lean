import Langlands.BaseChange.CyclicInductionInertAuxiliaryMatching
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.OrdinaryOrbitalNonzeroWindow
import Langlands.BaseChange.RegularEllipticOpen

/-! # The inert auxiliary test on the completion upstairs -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
open WeightedOrbitalEquiv
open scoped NumberField TensorProduct FiniteExtension PlaceCompletion

universe u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance glMeasurable {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _

private local instance glBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (p : Langlands.Global.FinitePlace K)

set_option hygiene false in local notation "Fᵥ" => p.adicCompletion K
set_option hygiene false in local notation "Dᵥ" => LocalBaseChangeAlgebra K L (Sum.inr p)

private local instance : Algebra Fᵥ Dᵥ := LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData p).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ :=
  (CompletionPadic.topologicalData p).localField

/-- At a unique place above `p`, the finite tensor and the completion upstairs
give the same topological general linear group by entrywise transport. -/
def uniquePlaceTensorGeneralLinearEquiv (w : FinitePlacesAbove L p)
    (hw : ∀ q : FinitePlacesAbove L p, q = w) (m : ℕ) :
    GeneralLinear m Dᵥ ≃ₜ* GeneralLinear m (w.1.adicCompletion L) :=
  let e := tensorUniqueCompletion p w hw
  let h := tensorUniqueCompletion_bicontinuous p w hw
  generalLinearRingEquiv e.toRingEquiv h.1 h.2

set_option backward.isDefEq.respectTransparency false in
/-- The upper member of the inert matching pair, read on the completion at the
unique upper place, has vanishing constant terms and a nonempty open set of
nonzero orbital integrals with regular elliptic lower image. -/
def CyclicInductionInertAuxiliaryCompletionTestStatement {m d : ℕ}
    (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (σ : L ≃ₐ[K] L) (e₀ : L) : Prop :=
  let eH := uniquePlaceTensorGeneralLinearEquiv p w hw m
  let ι := algebraRestrictionEmbedding
    (show Module.Basis (Fin d) Fᵥ Dᵥ from b.baseChange Fᵥ) m
  ∀ (μG : Measure (GeneralLinear (m * d) Fᵥ)) [μG.IsHaarMeasure]
    (μW : Measure (GeneralLinear m (w.1.adicCompletion L))) [μW.IsHaarMeasure],
    ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) Fᵥ)) (f : SchwartzBruhat (GeneralLinear m Dᵥ)),
      let fW := Hecke.TestFunction.pullback eH.symm.toHomeomorph f
      HasVanishingConstantTerms (φ : _ → ℂ) ∧ HasVanishingConstantTerms (f : _ → ℂ) ∧
      HasVanishingConstantTerms (fW : _ → ℂ) ∧
      (∀ g, φ g ≠ 0 → IsRegularElliptic g) ∧
      (∀ h, f h ≠ 0 → IsRegularElliptic (ι h)) ∧
      AreWeightedTransferMatching ι
        ((cyclicInductionPlaceCharacter χ hχ (.inr p)).comp GeneralLinear.determinant)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr p)) μG (μW.map eH.symm) φ f ∧
      ∃ U : Set (GeneralLinear m (w.1.adicCompletion L)), IsOpen U ∧ U.Nonempty ∧
        ∀ g ∈ U, IsRegularElliptic (ι (eH.symm g)) ∧
          ∀ (μ' : Measure (GeneralLinear m (w.1.adicCompletion L))) [μ'.IsHaarMeasure]
            (μg : Measure (glCentralizer g)) [μg.IsHaarMeasure] [μg.IsMulRightInvariant]
            (νg : Measure (LeftQuotient (glCentralizer g))),
            IsCompatible (glCentralizer g) μ' μg νg → orbitalIntegral g νg fW ≠ 0

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the upper test and its nonzero orbital integral to the unique completion. -/
theorem cyclicInductionInertAuxiliaryCompletionTest {m d : ℕ}
    (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (he : w.1.asIdeal.ramificationIdx (𝓞 K) = 1) (hm : 0 < m)
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχnorm : χ.HasNormKernel L) (σ : L ≃ₐ[K] L) (hσ : IsCyclicAlgebra σ d)
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) :
    CyclicInductionInertAuxiliaryCompletionTestStatement (m := m) p w hw b χ hχ σ e₀ := by
  classical
  intro μG _ μW _
  let F := Fᵥ
  let D := Dᵥ
  let E := w.1.adicCompletion L
  let : w.1.asIdeal.LiesOver p.asIdeal := w.2
  let e : D ≃ₐ[F] E := tensorUniqueCompletion p w hw
  let hE := tensorUniqueCompletion_bicontinuous p w hw
  let eH := uniquePlaceTensorGeneralLinearEquiv p w hw m
  let bD : Module.Basis (Fin d) F D := b.baseChange F
  let ι := algebraRestrictionEmbedding bD m
  let : ValuativeRel E := (CompletionPadic.topologicalData w.1).valuativeRel
  let : IsNonarchimedeanLocalField E := (CompletionPadic.topologicalData w.1).localField
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  let μH := μW.map eH.symm
  let : μH.IsHaarMeasure := eH.symm.isHaarMeasure_map μW
  obtain ⟨φ, f, hφCT, hfCT, hφell, hfell, hmatch, γ, hγ, μγ, hμγ, hright, νγ, hνγ, hne⟩ :=
    cyclicInductionInertPlaceAuxiliaryMatching p w hw he hm b χ hχ hχnorm σ hσ
      e₀ he₀ hEig μG μH
  let fW := Hecke.TestFunction.pullback eH.symm.toHomeomorph f
  have hfWCT : HasVanishingConstantTerms (fW : _ → ℂ) :=
    hasVanishingConstantTerms_comp_ringEquiv e.toRingEquiv.symm hE.2 hE.1 hfCT
  refine ⟨φ, f, hφCT, hfCT, hfWCT, hφell, hfell, hmatch, ?_⟩
  let c := bD.map e.toLinearEquiv
  have hι (g : GeneralLinear m D) : restrictionEmbedding c m (eH g) = ι g := by
    have hb (i : Fin d) : e.toRingHom (bD i) = c i := rfl
    have hcoord (x : D) (i : Fin d) : c.repr (e.toRingHom x) i = (RingHom.id F) (bD.repr x i) := by
      change bD.repr (e.symm (e x)) i = _
      rw [e.symm_apply_apply, RingHom.id_apply]
    have h := restrictionOver_map bD c (RingHom.id F) e.toRingHom hb hcoord g
    change restrictionOver c m (eH g) = _ at h
    change restrictionOver c m (eH g) = restrictionOver bD m g
    simpa only [Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply] using h
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  let τ := tensorFactorAut F σ
  let σ₁ := e.autCongr τ
  have hτ : IsCyclicAlgebra τ d := hσ.scalarExtension F
  have hσ₁ : IsCyclicAlgebra σ₁ d := by
    refine ⟨inferInstance, e.toLinearEquiv.finrank_eq.symm.trans hτ.2.1, inferInstance,
      (orderOf_injective e.autCongr.toMonoidHom e.autCongr.injective τ).trans hτ.2.2.2.1, ?_⟩
    intro x hx
    have hx' : e (τ (e.symm x)) = x := hx
    obtain ⟨a, ha⟩ := hτ.2.2.2.2 (e.symm x)
      (e.injective (hx'.trans (e.apply_symm_apply x).symm))
    change algebraMap F D a = e.symm x at ha
    exact ⟨a, (e.commutes a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply x))⟩
  have hregular (g : GeneralLinear m E) (hg : IsRegularElliptic (ι (eH.symm g))) :
      IsRegularSemisimple g := by
    have heq : restrictionEmbedding c m g = ι (eH.symm g) := by
      simpa only [eH.apply_symm_apply] using hι (eH.symm g)
    apply isRegularSemisimple_of_restrictionEmbedding hσ₁ c
    rw [heq]
    exact hg.1
  have hfW : Function.support fW ⊆ {g | IsRegularSemisimple g} :=
    fun g hg => hregular g (hfell (eH.symm g) hg)
  have hγW : IsRegularElliptic (ι (eH.symm (eH γ))) := by
    rwa [eH.symm_apply_apply]
  let μγW := μγ.map (centralizerEquiv eH γ)
  let νγW := νγ.map (quotientEquiv eH γ)
  let : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
  let : μγW.IsHaarMeasure := (centralizerEquiv eH γ).isHaarMeasure_map μγ
  let : μγW.IsMulRightInvariant := isMulRightInvariant_map (centralizerEquiv eH γ) μγ
  have hνγW : IsCompatible (glCentralizer (eH γ)) (μH.map eH) μγW νγW :=
    isCompatible_map eH γ μH μγ νγ hνγ
  have hneW : orbitalIntegral (eH γ) νγW fW ≠ 0 := by
    have h := (integrable_and_twistedOrbitalIntegral_map_equiv eH
      (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) γ νγ (fW : _ → ℂ)).2
    have hcomp : (fW : _ → ℂ) ∘ eH = f := by
      funext g
      exact congrArg f (eH.symm_apply_apply g)
    rw [hcomp] at h
    exact fun hz => hne (h.symm.trans hz)
  obtain ⟨V, hVo, hγV, hV⟩ := ordinaryOrbital_nonzeroWindow E m fW hfW (eH γ)
    (hregular (eH γ) hγW) (μH.map eH) μγW νγW hνγW hneW
  have hιc : Continuous ι := continuous_restrictionOver (m := m) bD
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let W : Set (GeneralLinear m E) := {g | IsRegularElliptic (ι (eH.symm g))}
  have hWo : IsOpen W := (isOpen_regularElliptic F (m * d)).preimage (hιc.comp eH.symm.continuous)
  refine ⟨V ∩ W, hVo.inter hWo, ⟨eH γ, hγV, hγW⟩, ?_⟩
  intro g hg
  exact ⟨hg.2, (hV g hg.1).2⟩

end Langlands.BaseChange
