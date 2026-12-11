import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.CyclicInductionAlgebraFactorProduct
import Langlands.BaseChange.CyclicInductionAuxiliaryCompactMatching
import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.BaseChange.CuspFormRingEquiv
import Langlands.BaseChange.RestrictionMatrixBaseChange
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.TraceFormula.GeneralLinearBaseChangeRationalData

/-! # Auxiliary matching in the global coordinates at an inert finite place -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.Correspondence Langlands.Unramified Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis Langlands.QuotientIntegration Langlands.Hecke
open WeightedOrbitalEquiv
open scoped NumberField TensorProduct FiniteExtension PlaceCompletion WithZero

universe u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance glMeasurable {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _

private local instance glBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem compactMatching_pullback
    {F D : Type u} [Field F] [Field D] [Algebra F D]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace D] [IsTopologicalRing D] [T2Space D] [IsModuleTopology F D]
    {p : ℕ} [Fact p.Prime] (P Q : PadicField.{u} p)
    [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic p) P.Carrier Q.Carrier]
    [FiniteDimensional P.Carrier Q.Carrier]
    (hModule : @IsModuleTopology P.Carrier P.canonicalTopologicalData.topology Q.Carrier _ _
      Q.canonicalTopologicalData.topology)
    (eF : F ≃+* P.Carrier) (eD : D ≃+* Q.Carrier)
    (hP : @Continuous F P.Carrier inferInstance P.canonicalTopologicalData.topology eF)
    (hP' : @Continuous P.Carrier F P.canonicalTopologicalData.topology inferInstance eF.symm)
    (hQ : @Continuous D Q.Carrier inferInstance Q.canonicalTopologicalData.topology eD)
    (hQ' : @Continuous Q.Carrier D Q.canonicalTopologicalData.topology inferInstance eD.symm)
    (hAlg : ∀ a : F, eD (algebraMap F D a) = algebraMap P.Carrier Q.Carrier (eF a))
    {m d : ℕ} (b : Module.Basis (Fin d) F D)
    (τ : D ≃ₐ[F] D) (σ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier)
    (hσe : ∀ x : D, eD (τ x) = σ (eD x)) (hσ : IsCyclicAlgebra σ d) (hm : 0 < m)
    (hram : P.canonicalTopologicalData.ramificationIndex = Q.canonicalTopologicalData.ramificationIndex)
    (κ : P.Carrierˣ →* Circle) (hk : κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier)
    (phase : D) (hphase : eD phase ≠ 0)
    (hEig : σ (eD phase) = (-1) ^ (m * (d - 1)) * eD phase)
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m D)) [μH.IsHaarMeasure] :
    ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m D)),
      HasVanishingConstantTerms (φ : _ → ℂ) ∧ HasVanishingConstantTerms (f : _ → ℂ) ∧
      (∀ g, φ g ≠ 0 → IsRegularElliptic g) ∧
      (∀ h, f h ≠ 0 → IsRegularElliptic (restrictionEmbedding b m h)) ∧
      AreKappaMatching b (κ.comp (Units.map eF.toMonoidHom)) τ phase μG μH φ f ∧
      ∃ γ : GeneralLinear m D, IsRegularElliptic (restrictionEmbedding b m γ) ∧
        let C := twistedCentralizer (MonoidHom.id _) γ
        ∃ (μT : Measure C) (_ : μT.IsHaarMeasure)
          (_ : μT.IsMulRightInvariant) (ν : Measure (LeftQuotient C)),
          IsCompatible C μH μT ν ∧ twistedOrbitalIntegral (MonoidHom.id _) γ ν f ≠ 0 := by
  let : TopologicalSpace P.Carrier := P.canonicalTopologicalData.topology
  let : ValuativeRel P.Carrier := P.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField P.Carrier := P.canonicalTopologicalData.localField
  let : TopologicalSpace Q.Carrier := Q.canonicalTopologicalData.topology
  let : ValuativeRel Q.Carrier := Q.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField Q.Carrier := Q.canonicalTopologicalData.localField
  have : IsModuleTopology P.Carrier Q.Carrier := hModule
  let eG := generalLinearRingEquiv (n := m * d) eF hP hP'
  let eH := generalLinearRingEquiv (n := m) eD hQ hQ'
  let c := basisUnderRingEquiv eF eD hAlg b
  let : (μG.map eG).IsHaarMeasure := eG.isHaarMeasure_map μG
  let : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
  obtain ⟨φ₀, f₀, hφCT, hfCT, hφell, hfell, hmatch, γ, hγ, μT, hT, hTR, ν, hν, hne⟩ :=
    cyclicInductionAuxiliaryCompactMatching p P Q σ d m hσ hm hram κ hk c (eD phase) hphase hEig
      (μG.map eG) (μH.map eH)
  let φ := Hecke.TestFunction.pullback eG.toHomeomorph φ₀
  let f := Hecke.TestFunction.pullback eH.toHomeomorph f₀
  have hComm (δ : GeneralLinear m D) :
      restrictionEmbedding c m (eH δ) =
        Matrix.GeneralLinearGroup.map eF.toRingHom (restrictionEmbedding b m δ) := by
    have hb (i : Fin d) : eD (b i) = c i := by
      apply c.repr.injective
      apply Finsupp.ext
      intro j
      rw [Module.Basis.repr_self, basisUnderRingEquiv_repr_apply, Module.Basis.repr_self]
      by_cases h : i = j <;> simp [h, eq_comm]
    exact restrictionOver_map b c eF.toRingHom eD.toRingHom hb
      (basisUnderRingEquiv_repr_apply eF eD hAlg b) δ
  refine ⟨φ, f, hasVanishingConstantTerms_comp_ringEquiv eF hP hP' hφCT,
    hasVanishingConstantTerms_comp_ringEquiv eD hQ hQ' hfCT,
    fun g hg => isRegularElliptic_of_map (m * d) eF.toRingHom g (hφell (eG g) hg),
    fun h hh => isRegularElliptic_of_map (m * d) eF.toRingHom _ (hComm h ▸ hfell (eH h) hh),
    ?_, ?_⟩
  · exact cyclicInductionMatchingRingEquiv F D P.Carrier Q.Carrier m d eF eD hP hP' hQ hQ'
      hAlg b τ σ hσe κ phase μG μH φ₀ f₀ hmatch
  · refine ⟨eH.symm γ, isRegularElliptic_of_map (m * d) eF.toRingHom _ (hComm _ ▸ ?_), ?_⟩
    · rwa [eH.apply_symm_apply]
    · let a := centralizerEquiv eH.symm γ
      let q := quotientEquiv eH.symm γ
      let : (μT.map a).IsHaarMeasure := a.isHaarMeasure_map μT
      let : (μT.map a).IsMulRightInvariant := isMulRightInvariant_map a μT
      refine ⟨μT.map a, inferInstance, inferInstance, ν.map q, ?_, ?_⟩
      · have h := isCompatible_map eH.symm γ (μH.map eH) μT ν hν
        have hμ : (μH.map eH).map eH.symm = μH := by
          rw [Measure.map_map (g := eH.symm) (f := eH)
            eH.symm.continuous.measurable eH.continuous.measurable]
          simp only [Function.comp_def, eH.symm_apply_apply, Measure.map_id']
        exact hμ ▸ h
      · have h := (integrable_and_twistedOrbitalIntegral_map_equiv eH.symm
          (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) γ ν (f : _ → ℂ)).2
        have hf : (f : _ → ℂ) ∘ eH.symm = f₀ := by
          funext x
          change f₀ (eH (eH.symm x)) = f₀ x
          rw [eH.apply_symm_apply]
        rw [hf] at h
        exact fun hz => hne (h.symm.trans hz)

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (p : Langlands.Global.FinitePlace K)

set_option hygiene false in local notation "Fᵥ" => p.adicCompletion K
set_option hygiene false in local notation "Dᵥ" => LocalBaseChangeAlgebra K L (Sum.inr p)

private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData p).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ :=
  (CompletionPadic.topologicalData p).localField

set_option backward.isDefEq.respectTransparency false in
private theorem completion_abs (x : Fᵥ) :
    cyclicInductionPlaceAbs (.inr p) x = LocalField.residueNormalizedAbsoluteValue Fᵥ x := by
  change ‖x‖ = _
  refine Eq.trans ?_ ((CompletionPadic.topologicalData p).residueNormalizedAbsoluteValue_eq_normalizedAbs x).symm
  by_cases hx : x = 0
  · rw [hx, norm_zero, PadicField.TopologicalData.normalizedAbs_zero]
  · have hv : (Valued.v : Valuation Fᵥ ℤᵐ⁰) x ≠ 0 := (map_ne_zero _).mpr hx
    rw [NumberField.FinitePlace.norm_def,
      (CompletionPadic.topologicalData p).normalizedAbs_of_ne_zero hx,
      HeckeEulerProduct.residueCardinality_eq, PadicField.TopologicalData.ord,
      FiniteExtension.topologicalData_discreteValuation,
      neg_neg, WithZeroMulInt.toNNReal_neg_apply _ hv]
    norm_cast

variable [FiniteDimensional K L] {m d : ℕ}

private local instance : Algebra Fᵥ Dᵥ := LocalBaseChangeAlgebra.algebra K L (.inr p)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the completed tensor coordinates at an unramified inert place, there are compact
matching cuspidal tests with regular elliptic support and a nonzero upper orbital integral. -/
def CyclicInductionInertPlaceAuxiliaryMatchingStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : Langlands.Global.FinitePlace K) [FiniteDimensional K L] {m d : ℕ}
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (σ : L ≃ₐ[K] L)
    (e₀ : L) : Prop :=
  let ι := algebraRestrictionEmbedding
    (show Module.Basis (Fin d) Fᵥ Dᵥ from b.baseChange Fᵥ) m
  ∀ (μG : Measure (GeneralLinear (m * d) Fᵥ)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m Dᵥ)) [μH.IsHaarMeasure],
    ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) Fᵥ)) (f : SchwartzBruhat (GeneralLinear m Dᵥ)),
      HasVanishingConstantTerms (φ : _ → ℂ) ∧ HasVanishingConstantTerms (f : _ → ℂ) ∧
      (∀ g, φ g ≠ 0 → IsRegularElliptic g) ∧
      (∀ h, f h ≠ 0 → IsRegularElliptic (ι h)) ∧
      AreWeightedTransferMatching ι
        ((cyclicInductionPlaceCharacter χ hχ (.inr p)).comp GeneralLinear.determinant)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr p)) μG μH φ f ∧
      ∃ γ : GeneralLinear m Dᵥ, IsRegularElliptic (ι γ) ∧
        let C := twistedCentralizer (MonoidHom.id _) γ
        ∃ (μT : Measure C) (_ : μT.IsHaarMeasure)
          (_ : μT.IsMulRightInvariant) (ν : Measure (LeftQuotient C)),
          IsCompatible C μH μT ν ∧ twistedOrbitalIntegral (MonoidHom.id _) γ ν f ≠ 0

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the compact auxiliary pair along the unique-place tensor equivalence. -/
theorem cyclicInductionInertPlaceAuxiliaryMatching
    (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
    (he : w.1.asIdeal.ramificationIdx (𝓞 K) = 1) (hm : 0 < m)
    (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχnorm : χ.HasNormKernel L) (σ : L ≃ₐ[K] L) (hσ : IsCyclicAlgebra σ d)
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) :
    CyclicInductionInertPlaceAuxiliaryMatchingStatement (m := m) p b χ hχ σ e₀ := by
  classical
  intro μG _ μH _
  let F := Fᵥ
  let D := Dᵥ
  let : w.1.asIdeal.LiesOver p.asIdeal := w.2
  let P := CompletionPadic.padicField p
  let Q := FiniteExtension.towerPadicField p w.1
  let e : D ≃ₐ[F] Q.Carrier := tensorUniqueCompletion p w hw
  let : Field D := IsField.toField (e.toRingEquiv.toMulEquiv.isField (Field.toIsField Q.Carrier))
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  let τ : D ≃ₐ[F] D := tensorFactorAut F σ
  let σ₀ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier := e.autCongr τ
  have hσD : IsCyclicAlgebra τ d := hσ.scalarExtension F
  have hσ₀ : IsCyclicAlgebra σ₀ d := by
    refine ⟨inferInstance, e.toLinearEquiv.finrank_eq.symm.trans hσD.2.1, inferInstance,
      (orderOf_injective e.autCongr.toMonoidHom e.autCongr.injective τ).trans hσD.2.2.2.1, ?_⟩
    intro x hx
    have hx' : e (τ (e.symm x)) = x := hx
    obtain ⟨a, ha⟩ := hσD.2.2.2.2 (e.symm x)
      (e.injective (hx'.trans (e.apply_symm_apply x).symm))
    exact ⟨a, by rw [← e.commutes, ha, e.apply_symm_apply]⟩
  let eD : D := Algebra.TensorProduct.includeRight e₀
  have hUnit : IsUnit eD :=
    (isUnit_iff_ne_zero.mpr he₀).map (Algebra.TensorProduct.includeRight : L →ₐ[K] D)
  have hEigD : τ eD = (-1) ^ (m * (d - 1)) * eD := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] D) (σ e₀) = _
    rw [hEig, map_mul, map_pow, map_neg, map_one]
  have hσe (x : D) : e (τ x) = σ₀ (e x) := by
    change e (τ x) = e (τ (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hEig₀ : σ₀ (e eD) = (-1) ^ (m * (d - 1)) * e eD := by
    rw [← hσe, hEigD, map_mul, map_pow, map_neg, map_one]
  let κ := cyclicInductionPlaceCharacter χ hχ (.inr p)
  obtain ⟨hgal, hgen⟩ := hσ.isGalois_and_zpowers
  let : IsGalois K L := hgal
  let : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, eq_top_iff.mpr (fun g _ => hgen g)⟩
  have hk : κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier := by
    ext a
    have hn := SetLike.ext_iff.mp (HeckeCharacter.finiteComponent_ker_eq_localNorm p w.1 hχnorm) a
    have hκ : Circle.toUnits (κ a) = χ.finiteComponent p a := Units.ext rfl
    have hinj : Function.Injective Circle.toUnits := fun _ _ h =>
      Circle.coe_injective (congrArg Units.val h)
    change κ a = 1 ↔ _
    rw [← hinj.eq_iff, hκ, map_one]
    exact hn
  have htop : FiniteExtension.towerTopologicalData p w.1 = Q.canonicalTopologicalData :=
    LocalFactor.PadicAbelian.topologicalData_ext (FiniteExtension.tower_topology_eq p w.1) rfl
  have hram : P.canonicalTopologicalData.ramificationIndex =
      Q.canonicalTopologicalData.ramificationIndex := by
    simpa only [htop, CompletionPadic.topologicalData_eq_canonicalTopologicalData p] using
      FiniteExtension.ramificationIndex_eq_of_ramificationIdx_eq_one p w.1 he
  let bD : Module.Basis (Fin d) F D := b.baseChange F
  have hP : @Continuous F P.Carrier inferInstance P.canonicalTopologicalData.topology
      (RingEquiv.refl F) := by
    rw [← CompletionPadic.completion_topology_eq p]
    exact continuous_id
  have hP' : @Continuous P.Carrier F P.canonicalTopologicalData.topology inferInstance
      (RingEquiv.refl F).symm := by
    rw [← CompletionPadic.completion_topology_eq p]
    exact continuous_id
  have hQ : @Continuous D Q.Carrier inferInstance Q.canonicalTopologicalData.topology e := by
    rw [← FiniteExtension.tower_topology_eq p w.1]
    exact (tensorUniqueCompletion_bicontinuous p w hw).1
  have hQ' : @Continuous Q.Carrier D Q.canonicalTopologicalData.topology inferInstance e.symm := by
    rw [← FiniteExtension.tower_topology_eq p w.1]
    exact (tensorUniqueCompletion_bicontinuous p w hw).2
  let : Algebra (Padic (CompletionPadic.residuePrime p)) P.Carrier := P.algebra
  let : Algebra (Padic (CompletionPadic.residuePrime p)) Q.Carrier := Q.algebra
  let : IsScalarTower (Padic (CompletionPadic.residuePrime p)) P.Carrier Q.Carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hModule : @IsModuleTopology P.Carrier P.canonicalTopologicalData.topology Q.Carrier _ _
      Q.canonicalTopologicalData.topology := by
    rw [← CompletionPadic.completion_topology_eq p, ← FiniteExtension.tower_topology_eq p w.1]
    exact isModuleTopology_adicCompletion w
  obtain ⟨φ, f, hφCT, hfCT, hφell, hfell, hmatch, hne⟩ :=
    compactMatching_pullback P Q hModule (RingEquiv.refl F) e.toRingEquiv hP hP' hQ hQ'
      e.commutes bD τ σ₀ hσe hσ₀ hm hram κ hk eD (hUnit.map e.toRingHom).ne_zero hEig₀ μG μH
  refine ⟨φ, f, hφCT, hfCT, hφell, hfell, ?_, hne⟩
  have hκ : κ.comp (Units.map (RingEquiv.refl F).toMonoidHom) = κ := by
    ext a
    rfl
  rw [hκ] at hmatch
  have hfactor :
      cyclicInductionPlaceFactor (m := m) b χ hχ σ e₀ (.inr p) =
        inductionTransferFactor bD κ τ eD := by
    funext a
    unfold cyclicInductionPlaceFactor
    rw [show cyclicInductionPlaceAbs (.inr p) = (LocalField.residueNormalizedAbsoluteValue F :
      F → ℝ) from funext (completion_abs p)]
    exact algebraInductionTransferFactor_eq_inductionTransferFactor bD κ τ eD a
  rw [hfactor]
  exact (areWeightedTransferMatching_iff_areKappaMatching _ _ _ _ _ _ _ _).mpr hmatch

end Langlands.BaseChange
