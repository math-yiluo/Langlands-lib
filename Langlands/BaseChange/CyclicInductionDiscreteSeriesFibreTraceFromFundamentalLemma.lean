import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement
import Langlands.BaseChange.CyclicInductionFibreNormCharacter
import Langlands.BaseChange.CyclicInductionFibreEigenvectorNormalization
import Langlands.BaseChange.CyclicInductionDistinguishedRegularTransfer
import Langlands.TraceFormula.CyclicInductionFibreLocalTests
import Langlands.TraceFormula.CyclicInductionFibreAtSphericalLevel
import Langlands.TraceFormula.CyclicInductionCompositeGeometricComparisonAtLevels
import Langlands.TraceFormula.CyclicInductionDistinguishedSelectionTest
import Langlands.TraceFormula.CyclicInductionFiniteSelectingTests
import Langlands.TraceFormula.CyclicInductionIsolatedSelectingTest

/-! # The simple trace argument for the cyclic induction fibre identity -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField IsDedekindDomain
open Langlands.Automorphic
open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.TraceFormula.WeilGeneralLinearCuspidalTransport
open scoped CategoryTheory.MonObj CompactlySupported Classical TensorProduct FiniteExtension
open scoped Langlands.TraceFormula.PlaceCompletion Matrix.Norms.Operator

namespace Langlands.BaseChange

open Langlands.TraceFormula.GlobalizationTensor

universe u v uW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5200

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (rank : ℕ) :
    MeasurableSpace (GeneralLinear rank A) := borel _
private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (rank : ℕ) :
    BorelSpace (GeneralLinear rank A) := ⟨rfl⟩
private local instance (K : Type) [Field K] [NumberField K] (rank : ℕ) :
    MeasurableSpace (InfiniteAdelicGL K rank) := borel _
private local instance (K : Type) [Field K] [NumberField K] (rank : ℕ) :
    BorelSpace (InfiniteAdelicGL K rank) := ⟨rfl⟩

private theorem archimedeanMatrix_locallyCompact (K : Type) [Field K] (rank : ℕ)
    (a : NumberField.InfinitePlace K) : LocallyCompactSpace (GeneralLinear rank a.Completion) := by
  let : RCLike a.Completion := InfinitePlaceGroupPoints.completionRCLike K a
  let : LocallyCompactSpace (Matrix (Fin rank) (Fin rank) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin rank → Fin rank → a.Completion))
  exact (Units.isOpenEmbedding_val (R := Matrix (Fin rank) (Fin rank) a.Completion)).locallyCompactSpace

/-- The simple trace comparison reduces the prescribed fibre identity to the
cyclic induction fundamental lemma at the finite completions of number fields. -/
def CyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemmaStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{0, 0} →
    CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW}

set_option maxHeartbeats 2600000 in
private theorem integral_basis_fin (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (d : ℕ) (h : Module.finrank K L = d) :
    ∃ b : Module.Basis (Fin d) K L, ∀ j, ∃ z : 𝓞 L, (z : L) = b j := by
  obtain ⟨J, hJ, b, hb⟩ := GeneralLinearIntegralFamily.exists_basis_integral K L
  let := hJ
  have hCard : Fintype.card J = d := (Module.finrank_eq_card_basis b).symm.trans h
  let e : J ≃ Fin d := Fintype.equivOfCardEq (hCard.trans (Fintype.card_fin d).symm)
  refine ⟨b.reindex e, fun i => ?_⟩
  simpa only [Module.Basis.reindex_apply] using hb (e.symm i)

set_option maxHeartbeats 2500000 in
private theorem model_sign_eigenvector {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : Type} [Field A] [Algebra K A] {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    (ψ : A ⊗[K] L ≃+* E) (σ : L ≃ₐ[K] L) (σ₀ : E ≃ₐ[F] E)
    (hψ : ∀ y, ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) σ y) = σ₀ (ψ y))
    (ε : L) (r d : ℕ) (hne : ε ≠ 0) (hsg : σ ε = (-1) ^ ((r + 1) * (d - 1)) * ε) :
    ψ (Algebra.TensorProduct.includeRight ε) ≠ 0 ∧
      σ₀ (ψ (Algebra.TensorProduct.includeRight ε)) =
        (-1) ^ ((r + 1) * (d - 1)) * ψ (Algebra.TensorProduct.includeRight ε) := by
  let i : L →+* E := ψ.toRingHom.comp (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L).toRingHom
  have hi (x : L) : σ₀ (i x) = i (σ x) := (hψ (Algebra.TensorProduct.includeRight x)).symm
  refine ⟨(map_ne_zero i).mpr hne, (hi ε).trans ?_⟩
  rw [hsg, map_mul, map_pow, map_neg, map_one]
  rfl

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 230000 in
theorem cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma :
    CyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemmaStatement.{u, v, uW} := by
  classical
  intro hFL F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d r hσ₀ K L _ _ _ _ _ _ _ σ hσ hSplit
    p φ ψ hφ hφ' hψbase hψaut hψtop hInert κ hκ hker b₀ e₀ he₀ heig₀ W _ _ τ hI hSq n hn w₀ hw₀
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hσ.pos.ne'
  have hn' : n = (r + 1) * l + r := Nat.succ.inj hn
  subst n
  have hw₀' : w₀ = placeAbove L p := (hw₀ _).symm
  subst w₀
  let w₀ : FinitePlacesAbove L p := placeAbove L p
  let A := p.adicCompletion K
  let D := A ⊗[K] L
  let : TopologicalSpace D := moduleTopology A D
  let : IsModuleTopology A D := ⟨rfl⟩
  let : IsTopologicalRing D := IsModuleTopology.isTopologicalRing A D
  obtain ⟨hψ, hψ'⟩ : Continuous ψ ∧ Continuous ψ.symm := hψtop
  let : FiniteDimensional K L := hσ.1
  let : IsGalois K L := hσ.isGalois_and_zpowers.1
  let θ := ψ.symm.trans (tensorUniqueCompletion p w₀ hw₀).toRingEquiv
  have hθ : Continuous θ ∧ Continuous θ.symm := fibreUpperCompletion_bicontinuous p w₀ hw₀ ψ ⟨hψ, hψ'⟩
  let rank := r + 1
  let lowerIndex := (r + 1) * l + r
  let N := (r + 1) * (l + 1)
  let hRank : lowerIndex + 1 = N := rfl
  let reference (T : CuspidalOperatorRealization L r) (Q : CuspidalSpectralPresentation.{0, 0} T) : Prop :=
    Nonempty ((presentationComponentVia Q w₀.1 θ).Equiv τ)
  have hPos : 0 < rank := Nat.succ_pos r
  obtain ⟨b, hb⟩ := integral_basis_fin K L (l + 1) hσ.2.1
  obtain ⟨ε, hε, hSign⟩ := exists_ne_zero_sign_eigenvector hσ rank
  let ε₀ := ψ (Algebra.TensorProduct.includeRight ε)
  have hSign₀ := model_sign_eigenvector ψ σ σ₀ hψaut ε r (l + 1) hε hSign
  obtain ⟨χ, hNorm, hLocal⟩ := cyclicInductionFibreNormCharacter K L σ (l + 1) hσ p w₀ hw₀
    F E φ ψ hψbase κ hker
  let hFin := hNorm.hasFiniteOrder
  have hU : χ.IsUnitary := hFin.norm_apply
  have hInf : χ.HasPrescribedInfinityComponent 1 :=
    cyclicInduction_hasPrescribedInfinityComponent_one K χ hNorm.isTrivialOnNorm σ (l + 1) hSplit
  have hSupply (B : Finset (Langlands.Global.FinitePlace K)) :
      ∃ q : Langlands.Global.FinitePlace K,
        q ∉ B ∧ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) q.asIdeal).IsPrime := by
    obtain ⟨q, hq, _, hprime⟩ := hInert B 0
    exact ⟨q, hq, hprime⟩
  let : ∀ a : NumberField.InfinitePlace K,
      LocallyCompactSpace (GeneralLinear N (placeCompletion K (.inl a))) :=
    archimedeanMatrix_locallyCompact K N
  let : ∀ a : NumberField.InfinitePlace L, LocallyCompactSpace (GeneralLinear rank a.Completion) :=
    archimedeanMatrix_locallyCompact L rank
  let : ∀ a : NumberField.InfinitePlace K,
      LocallyCompactSpace (GeneralLinear rank (LocalBaseChangeAlgebra K L (.inl a))) :=
    fun a => (infiniteWeilMatrixCoordinates K L a rank).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let μG : (i : Place K) → Measure (GeneralLinear N (placeCompletion K i))
    | .inl a => Measure.haar
    | .inr q => finiteIntegralHaar K N q
  let μH : (i : Place K) → Measure (GeneralLinear rank (LocalBaseChangeAlgebra K L i))
    | .inl a => Measure.haar
    | .inr q => finiteWeilProductHaar K L rank q
  have hHaar (i : Place K) : (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure := by
    cases i with
    | inl a => exact ⟨
        inferInstanceAs ((Measure.haar :
          Measure (GeneralLinear N (placeCompletion K (.inl a)))).IsHaarMeasure),
        inferInstanceAs ((Measure.haar :
          Measure (GeneralLinear rank (LocalBaseChangeAlgebra K L (.inl a)))).IsHaarMeasure)⟩
    | inr q => exact ⟨finiteIntegralHaar_isHaar K N q, finiteWeilProductHaar_isHaar K L rank q⟩
  let : ∀ a : NumberField.InfinitePlace K, (μG (.inl a)).IsHaarMeasure := fun a => (hHaar (.inl a)).1
  let : ∀ a : NumberField.InfinitePlace K, (μH (.inl a)).IsHaarMeasure := fun a => (hHaar (.inl a)).2
  let νG : Measure (InfiniteAdelicGL K N) := Measure.haar
  let νH : Measure (InfiniteAdelicGL L rank) := Measure.haar
  let G := cyclicBaseGroup K N
  let H := cyclicBaseGroup L rank
  let TH := Gm (Spec (CommRingCat.of L))
  let iH : TH.toGrp ⟶ H := GroupScheme.GeneralLinear.scalarTorus (Fin rank) (CommRingCat.of L)
  let eH := splitTorus.gmIso (Spec (CommRingCat.of L))
  let hiH := scalarCharacter_injective L r
  let hcH := scalar_isCentral L r
  let : (characterRestrict iH).range.FiniteIndex := scalarCharacter_finiteIndex L r
  let TG := Gm (Spec (CommRingCat.of K))
  let iG : TG.toGrp ⟶ G := GroupScheme.GeneralLinear.scalarTorus (Fin N) (CommRingCat.of K)
  let eG := splitTorus.gmIso (Spec (CommRingCat.of K))
  let hiG := scalarCharacter_injective K lowerIndex
  let hcG := scalar_isCentral K lowerIndex
  let : (characterRestrict iG).range.FiniteIndex := scalarCharacter_finiteIndex K lowerIndex
  let : (Measure.haar : Measure (normOneSubgroup L H)).IsMulRightInvariant :=
    normOneHaarRightInvariant L H (isConnectedReductive_generalLinear L (Fin rank)).smooth
      (isConnectedReductive_generalLinear L (Fin rank)).connectedSpace
  let : (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
    normOneHaarRightInvariant K G (isConnectedReductive_generalLinear K (Fin N)).smooth
      (isConnectedReductive_generalLinear K (Fin N)).connectedSpace
  let hPD := parabolicDynamic.{0}
  let Δ := cyclicInductionPlaceFactor (m := rank) b χ hU σ ε
  let ωG := (adelicUnitaryDeterminant K N χ hFin).toMonoidHom
  let weight (i : Place K) := (cyclicInductionPlaceCharacter χ hU i).comp (GeneralLinear.determinant (n := N))
  have hWeight (i : Place K) : ωG.comp ((ofPlace K G i).comp (localGLEquiv K N i).symm.toMonoidHom) =
      weight i := MonoidHom.ext fun y => cyclicInductionAdelicDetCharacter_ofPlace K N χ hU i y
  obtain ⟨s₀, c, _, _, _, hSpherical, hUnitMatch, hComparison⟩ :=
    cyclicInductionCompositeGeometricComparisonAtLevels K L l r σ b ε
      TH iH hiH PUnit eH hcH TG iG hiG PUnit eG hcG χ hU hNorm μG μH
      hFL hσ hb hε hSign hHaar (fun _ => ⟨rfl, rfl⟩) {p} ∅
  obtain ⟨g₀, hComm, hReg, hMatch⟩ := cyclicInductionFibreLocalTests K L p w₀ hw₀ σ ε χ hU
    F E φ ψ hφ hφ' hψ hψ' σ₀ hψbase hψaut r l b b₀ κ hLocal
  let cG := (fibreReindexedGroupEquiv p φ hφ hφ' hRank).symm.trans (continuousInnerEquiv g₀)
  let cH := (generalLinearRingEquiv (n := rank) θ hθ.1 hθ.2).symm
  let cT := finiteTensorUniqueMatrixEquiv p w₀ hw₀ rank
  let emb₀ : GeneralLinear rank D →* GeneralLinear N A :=
    algebraRestrictionEmbedding (localBasis K L b (.inr p)) rank
  let μp := finiteIntegralHaar K N p
  let μw := finiteIntegralHaar L rank w₀.1
  let : μp.IsHaarMeasure := finiteIntegralHaar_isHaar K N p
  let : μw.IsHaarMeasure := finiteIntegralHaar_isHaar L rank w₀.1
  let : (μH (.inr p)).IsHaarMeasure := (hHaar (.inr p)).2
  let : (μw.map cH).IsHaarMeasure := cH.isHaarMeasure_map μw
  let : (μp.map cG).IsHaarMeasure := cG.isHaarMeasure_map μp
  have hModelMeasure : (μH (.inr p)).map (cT.trans cH) = μw.map cH := by
    change (μH (.inr p)).map (cH ∘ cT) = μw.map cH
    calc
      _ = ((μH (.inr p)).map cT).map cH :=
        (Measure.map_map cH.continuous.measurable cT.continuous.measurable).symm
      _ = _ := congrArg (Measure.map cH) (finiteWeilProductHaar_map_unique p w₀ hw₀ rank)
  obtain ⟨fSel, hInv, hCompatible, _, hWindow, hDetector⟩ :=
    cyclicInductionDistinguishedSelectionTest.{u,v,0,uW,0} F E σ₀ (l + 1) r hσ₀ κ hker b₀ ε₀
      hSign₀.1 hSign₀.2 L w₀.1 θ hθ.1 hθ.2 μw W τ hSq.isAdmissible hI hSq
  let f₀ := TestFunction.pullback cH.toHomeomorph fSel
  obtain ⟨s, p₁, p₂, w₁, w₂, hw₁, hw₂, x, fFinite, φFinite, hss, hp, hp₁, hp₂, h01, h02, h12,
      hx, hxRest, hxLoc, hx₂, hAt₀, hCuspK, hCuspL, hEllK, hEllL, hTail, hOrb, hFinMatch⟩ :=
    cyclicInductionFiniteSelectingTests (m := rank) b σ ε χ hU hPos hσ hε hSign hNorm hSupply
      s₀ p w₀ hw₀ f₀ hWindow
  have hw₁' : w₁ = placeAbove L p₁ := (hw₁ _).symm
  have hw₂' : w₂ = placeAbove L p₂ := (hw₂ _).symm
  subst w₁
  subst w₂
  let s0 : s := ⟨p, hp⟩
  let s1 : s := ⟨p₁, hp₁⟩
  let s2 : s := ⟨p₂, hp₂⟩
  let R : Finset s := {s0, s1, s2}
  let j0 : R := ⟨s0, by simp [R]⟩
  let j1 : R := ⟨s1, by simp [R]⟩
  let j2 : R := ⟨s2, by simp [R]⟩
  have hj01 : j0 ≠ j1 := fun h => h01 (congrArg (fun j : R => j.1.1) h)
  have hj02 : j0 ≠ j2 := fun h => h02 (congrArg (fun j : R => j.1.1) h)
  have hj12 : j1 ≠ j2 := fun h => h12 (congrArg (fun j : R => j.1.1) h)
  let placeOver (j : R) : FinitePlacesAbove L j.1.1 := placeAbove L j.1.1
  have uniqueOver (j : R) (q : FinitePlacesAbove L j.1.1) : q = placeOver j := by
    have hj : j.1 = s0 ∨ j.1 = s1 ∨ j.1 = s2 := by
      simpa only [R, Finset.mem_insert, Finset.mem_singleton] using j.2
    have hj' : j = j0 ∨ j = j1 ∨ j = j2 := hj.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
    rcases hj' with hj | hj | hj <;> subst j
    · exact hw₀ q
    · exact hw₁ q
    · exact hw₂ q
  have hNewUnit (q : Langlands.Global.FinitePlace K) (hq : q ∉ s)
      (ν₁ : Measure (GeneralLinear N (placeCompletion K (.inr q))))
      (ν₂ : Measure (GeneralLinear rank (LocalBaseChangeAlgebra K L (.inr q))))
      (h₁ : ν₁.IsHaarMeasure) (h₂ : ν₂.IsHaarMeasure)
      (h₃ : ν₁ (glUnitSet K N (.inr q)) = 1) (h₄ : ν₂ (localUnitSet K L rank (.inr q)) = 1) :
      AreWeightedTransferMatching (algebraRestrictionEmbedding (localBasis K L b (.inr q)) rank)
        (weight (.inr q)) (Δ (.inr q)) ν₁ ν₂
        ((glUnitSet K N (.inr q)).indicator 1) ((localUnitSet K L rank (.inr q)).indicator 1) := by
    rw [← hWeight]
    exact hUnitMatch q (fun h => hq (hss h)) ν₁ ν₂ h₁ h₂ h₃ h₄
  have hArchOne (a : NumberField.InfinitePlace K) (g : GeneralLinear N a.Completion) : weight (.inl a) g = 1 := by
    apply Circle.ext
    change (χ.infiniteComponent a (GeneralLinear.determinant g) : ℂ) = 1
    rw [χ.infiniteComponent_eq_one_of_hasPrescribedInfinityComponent_one hInf a]
    rfl
  obtain ⟨bK, bL, aK, aL, hArch, haK, haL, _, haLNN, haLPos⟩ :=
    cyclicInductionInfinitePositiveKernels (K := K) (L := L) hPos b χ hU hInf σ hσ hSplit ε hε hSign
      (fun a => weight (.inl a)) hArchOne (fun a => μG (.inl a)) (fun a => μH (.inl a))
      (AdelicGL.infinite L rank (AdelicGL.rational L rank x))
  let δ : GeneralLinear N A := emb₀ (localRational K L rank (.inr p) x)
  have hδ : IsRegularSemisimple δ := by
    change IsRegularSemisimple
      (algebraRestrictionEmbedding (localBasis K L b (.inr p)) rank (localRational K L rank (.inr p) x))
    rw [algebraRestrictionEmbedding_localRational]
    exact isRegularSemisimple_map_restrictionEmbedding b x hxRest.1 (.inr p)
  obtain ⟨Φ₀, F₀, hRegK, hRegL, hRegMatch, _, hRegKeep⟩ :=
    cyclicInductionDistinguishedRegularTransfer (Fp := A) (A := D) (m := rank) (d := l + 1)
      σ₀ hσ₀ κ hker b₀ ε₀ hSign₀.1 hSign₀.2 cG (cT.trans cH) emb₀ hComm hReg
      (weight (.inr p)) (Δ (.inr p)) μp (μH (.inr p))
      (fun Φ f h => hMatch Φ f (hModelMeasure ▸ h)) fSel (hModelMeasure.symm ▸ hCompatible) δ hδ
  have hIsolation := cyclicInductionIsolatedSelectingTest (K := K) (L := L) r (l + 1) b
    TH iH hiH PUnit eH hcH TG iG hiG PUnit eG hcG σ ε χ hU μG μH s R j0 j1 j2 placeOver uniqueOver hPD
  have hIsolationHaar := hIsolation
    hσ hε hSign hNorm (fun i _ => hHaar i)
    (fun q hq ν₁ ν₂ h₁ h₂ h₃ h₄ =>
      hNewUnit q (fun h => hq ((finite_mem_numberFieldLevelPlaces K s q).mpr h)) ν₁ ν₂ h₁ h₂ h₃ h₄)
  have hIsolationRational := hIsolationHaar
    hj01 hj02 hj12 x hx hxRest hxLoc hx₂ (fun i hi => (hTail i hi).1)
  have hIsolationArch := hIsolationRational aL bL bK haL (fun g => (haLNN g).1) haLPos hArch
  have hIsolationFinite := hIsolationArch
    (fun q => fFinite q.1) (fun q => φFinite q.1) f₀ hAt₀ (fun q => hOrb q.1 q.2)
    (fun q hq => hFinMatch q.1 q.2 (fun h => hq (Subtype.ext h))) hCuspK hCuspL hEllK hEllL
  have hIsolationTests := hIsolationFinite Φ₀ F₀
  have hIsolationSupport := hIsolationTests hRegK hRegL
  have hIsolationRegular := hIsolationSupport (by
    -- Both completion field structures give the same coefficient ring in these predicates.
    unfold AreWeightedTransferMatching WeightedTransferMatchAt IsRegularSemisimple at hRegMatch ⊢
    exact hRegMatch)
  have hKeep (g : GeneralLinear rank D) (y : GeneralLinear N A)
      (hy : emb₀ g = y⁻¹ * δ * y) : F₀ g = fFinite p g := by
    calc
      F₀ g = f₀ (cT g) := hRegKeep g y hy
      _ = fFinite p g :=
        (congrArg (fun t : SchwartzBruhat (GeneralLinear rank D) => t g) hAt₀).symm
  have hIsolated := hIsolationRegular hKeep
  obtain ⟨FNew, BNew, kDim, aU, fL, hAwayMatch, hCTK, hRegEllK, hAt, hAway, hCTL, hRegEllL,
      hExpand, hNonzero⟩ := hIsolated
  let X := CyclicInductionModelMatchingPair σ₀ κ b₀ ε₀ (μp.map cG) (μw.map cH)
  let lower (y : X) := Function.update BNew s0 (TestFunction.pullback cG.toHomeomorph y.val.1)
  let compTest (y : X) := TestFunction.pullback cH.toHomeomorph y.val.2
  let upper (y : X) := Function.update FNew s0 (TestFunction.pullback cT.toHomeomorph (compTest y))
  have hLowerAway (y : X) (q : s) (hq : q ≠ s0) : lower y q = BNew q := Function.update_of_ne hq ..
  have hLower₀ (y : X) : lower y s0 = TestFunction.pullback cG.toHomeomorph y.val.1 := Function.update_self ..
  have hUpper₀ (y : X) : upper y s0 = TestFunction.pullback cT.toHomeomorph (compTest y) := Function.update_self ..
  have hComparisonMatch (y : X) (q : s) : AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b (.inr q.1)) rank)
      (weight (.inr q.1)) (Δ (.inr q.1)) (μG (.inr q.1)) (μH (.inr q.1)) (lower y q) (upper y q) := by
    by_cases hq : q = s0
    · subst q
      rw [hLower₀, hUpper₀]
      have hm : AreWeightedTransferMatching (F := A) (E := D)
          emb₀ (weight (.inr p)) (Δ (.inr p)) μp (μH (.inr p))
          (TestFunction.pullback cG.toHomeomorph y.val.1) (TestFunction.pullback cT.toHomeomorph (compTest y)) :=
        hMatch y.val.1 y.val.2 y.property.2.2
      unfold AreWeightedTransferMatching WeightedTransferMatchAt IsRegularSemisimple at hm ⊢
      exact hm
    · rw [hLowerAway y q hq, show upper y q = FNew q from Function.update_of_ne hq ..]
      exact hAwayMatch q hq
  have hComparisonReg (y : X) : (∀ g, lower y s0 g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ g, upper y s0 g ≠ 0 → IsRegularSemisimple (emb₀ g) := by
    constructor
    · intro g hg
      apply (hReg g).mp
      apply y.property.1
      rw [hLower₀ y] at hg
      exact hg
    · intro g hg
      change GeneralLinear rank D at g
      apply (hReg (emb₀ g)).mp
      have hTest : y.val.2 (cH (cT g)) ≠ 0 := by
        rw [hUpper₀ y] at hg
        exact hg
      exact (hComm g).symm ▸ y.property.2.1 _ hTest
  let dK := GeneralLinearGroupPoints.infiniteHomeomorph K N
  let dL := GeneralLinearGroupPoints.infiniteHomeomorph L rank
  let : (νG.map dK.symm).IsHaarMeasure := dK.symm.isHaarMeasure_map νG
  let : (νH.map dL.symm).IsHaarMeasure := dL.symm.isHaarMeasure_map νH
  have hIntK : Integrable ((archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK)
      (νG.map dK.symm) := ((archimedeanTensorTest K N bK).continuous.comp dK.continuous).integrable_of_hasCompactSupport
        ((archimedeanTensorTest K N bK).hasCompactSupport.comp_homeomorph dK.toHomeomorph)
  have hIntL : Integrable (aL.val.val ∘ dL) (νH.map dL.symm) :=
    ((kernelTest L rank aL).continuous.comp dL.continuous).integrable_of_hasCompactSupport
      ((kernelTest L rank aL).hasCompactSupport.comp_homeomorph dL.toHomeomorph)
  have hLvl := cyclicInductionFibreAtSphericalLevel K L l b r hPD hPD
    TH iH hiH PUnit eH hcH TG iG hiG PUnit eG hcG χ hFin μG μH Δ νG νH s c
    σ ε hU s0 w₀ hw₀ φ ψ hRank σ₀ κ b₀ ε₀ τ
  have hCoordinates := hLvl
    hσ hσ₀ hφ hφ' hψbase hψaut hθ.1 hθ.2 hκ hker hSign₀.1 hSign₀.2 hNorm hInf hLocal
  have hSphericalGeometry := hCoordinates
    (fun q => hSpherical q.1 (fun h => q.2 (hss h))) (fun _ => ⟨rfl, rfl, rfl⟩)
  have hGeometricIdentity := hSphericalGeometry (fun s' hs => hComparison s' (hss.trans hs))
  have hLocalGeometry := hGeometricIdentity inferInstance inferInstance
  have hArchGlobal (a : NumberField.InfinitePlace K) : AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b (.inl a)) rank)
      (ωG.comp ((ofPlace K G (.inl a)).comp (localGLEquiv K N (.inl a)).symm.toMonoidHom))
      (Δ (.inl a)) (μG (.inl a)) (μH (.inl a)) (bK a) (bL a) := by
    rw [hWeight (.inl a)]
    exact hArch a
  have hSelecting := hLocalGeometry bK bL aK aL haK haL
    hArchGlobal hIntK hIntL g₀ fSel hInv hDetector
    aU (fL f₀) (hAt f₀) (⟨finitePreimagePlace K L s s1 (placeOver j1), hCTL f₀⟩)
    (⟨finitePreimagePlace K L s s2 (placeOver j2), hRegEllL f₀⟩) hNonzero
  have hComparisonMatchGlobal (y : X) (q : s) : AreWeightedTransferMatching
      (algebraRestrictionEmbedding (localBasis K L b (.inr q.1)) rank)
      (ωG.comp ((ofPlace K G (.inr q.1)).comp (localGLEquiv K N (.inr q.1)).symm.toMonoidHom))
      (Δ (.inr q.1)) (μG (.inr q.1)) (μH (.inr q.1)) (lower y q) (upper y q) := by
    rw [hWeight (.inr q.1)]
    exact hComparisonMatch y q
  have hTests := hSelecting BNew lower
    (fun y k => fL (compTest y) k) upper hLowerAway (fun y k q hq => hAway (compTest y) f₀ k q hq) hLower₀
    (fun y k => hAt (compTest y) k) (fun y => hExpand (compTest y))
  have hMatchedTests := hTests (by
    intro y q
    have hm := hComparisonMatchGlobal y q
    unfold AreWeightedTransferMatching WeightedTransferMatchAt IsRegularSemisimple at hm ⊢
    exact hm)
  have hRegularTests := hMatchedTests (by
    intro y
    refine ⟨s0, ?_⟩
    have hr := hComparisonReg y
    unfold IsRegularSemisimple at hr ⊢
    exact hr)
  have hFibre := hRegularTests
    (fun y => ⟨s1, by rw [hLowerAway y s1 (fun eq => h01 (congrArg Subtype.val eq).symm)]; exact hCTK⟩)
    (fun y => ⟨finitePreimagePlace K L s s1 (placeOver j1), hCTL (compTest y)⟩)
    (fun y => ⟨s2, by rw [hLowerAway y s2 (fun eq => h02 (congrArg Subtype.val eq).symm)]; exact hRegEllK⟩)
    (fun y => ⟨finitePreimagePlace K L s s2 (placeOver j2), hRegEllL (compTest y)⟩)
  -- Use the same distinguished place coordinates in the fibre data and the target.
  dsimp only [s0, w₀] at hFibre
  have hNormalize := cyclicInductionFibreEigenvectorNormalization (n := (r + 1) * l + r)
    σ₀ hRank p w₀.1 φ θ b₀ κ hσ₀ ε₀ e₀
    hSign₀.1 he₀ hSign₀.2 heig₀ reference
  dsimp only [reference, θ, w₀] at hNormalize
  have hNormalized := hNormalize hFibre
  obtain ⟨mG, hmG, mH, hmH, T, P, hP, hReference, I, ρ, Q, hQ, a, a₀, hρ,
      hComponents, hEuler, hGalois, hCoefficients, ha₀, J, Ξ, B, hB, A', c', hΞ, hIntertwining, hTrace⟩ :=
    hNormalized
  refine ⟨mG, hmG, mH, hmH, T, P, hP, ?_, ?_⟩
  · exact hReference
  refine ⟨I, ρ, Q, hQ, a, a₀, hρ, hComponents, hEuler, hGalois, hCoefficients, ha₀, ?_⟩
  refine ⟨J, Ξ, B, hB, A', c', hΞ, hIntertwining, ?_⟩
  intro Φ f hΦ hf hM
  exact hTrace Φ f hΦ hf hM

end Langlands.BaseChange
