import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.KappaRestrictionOrbitalDetectionStatement
import Langlands.BaseChange.KappaInertAuxiliaryWindow
import Langlands.BaseChange.KappaTrivialCentralizerRestrictionProof
import Langlands.BaseChange.KappaUnramifiedCuspidalTestProof
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.TraceFormula.CyclicFieldGlobalizationProof
import Langlands.TraceFormula.CyclicFinitePlaceSelection
import Langlands.TraceFormula.KappaLocalTransport
import Langlands.TraceFormula.KappaWeightedGlobalTest

/-!
# Detection of orbital integrals on restricted matrices

See `KappaRestrictionOrbitalDetectionProof.md`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NumberField TensorProduct

namespace Langlands.BaseChange

open Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open Global.PositiveRealTorus
open AuxiliaryTransfer GroupScheme HarmonicAnalysis JacquetLanglands QuotientIntegration TraceFormula

universe u v uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme _ _

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement _ _

private local instance completionValuativeRel {K : Type} [Field K] [NumberField K]
    (w : Global.FinitePlace K) : ValuativeRel (w.adicCompletion K) :=
  (CompletionPadic.topologicalData w).valuativeRel

private local instance completionLocalField {K : Type} [Field K] [NumberField K]
    (w : Global.FinitePlace K) : IsNonarchimedeanLocalField (w.adicCompletion K) :=
  (CompletionPadic.topologicalData w).localField

private theorem exists_basis_map_restriction
    {R F D E : Type*} [Field R] [Field F] [CommRing D] [CommRing E]
    [Algebra R D] [Algebra F E] {m d : ℕ}
    (p : R ≃+* F) (e : D ≃+* E)
    (he : ∀ a, e (algebraMap R D a) = algebraMap F E (p a))
    (b : Module.Basis (Fin d) R D) :
    ∃ b' : Module.Basis (Fin d) F E, ∀ t : GeneralLinear m D,
      restrictionOver b' m (Matrix.GeneralLinearGroup.map e.toRingHom t) =
        Matrix.GeneralLinearGroup.map p.toRingHom (restrictionOver b m t) := by
  classical
  have hsmul (a : R) (x : D) : e (a • x) = p a • e x := by
    rw [Algebra.smul_def, map_mul, he, Algebra.smul_def]
  let c : E ≃ₗ[F] (Fin d → F) :=
    { toEquiv := e.symm.toEquiv.trans
        (b.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => p.toEquiv))
      map_add' x y := by
        ext i
        change p (b.equivFun (e.symm (x + y)) i) =
          p (b.equivFun (e.symm x) i) + p (b.equivFun (e.symm y) i)
        rw [map_add, map_add, Pi.add_apply, map_add]
      map_smul' a x := by
        have hx : e.symm (a • x) = p.symm a • e.symm x := by
          apply e.injective
          rw [e.apply_symm_apply, hsmul, p.apply_symm_apply, e.apply_symm_apply]
        ext i
        change p (b.equivFun (e.symm (a • x)) i) = a * p (b.equivFun (e.symm x) i)
        rw [hx, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p.apply_symm_apply] }
  let b' := Module.Basis.ofEquivFun c
  have hcoord (x : D) (i : Fin d) : b'.repr (e x) i = p (b.repr x i) := by
    rw [Module.Basis.ofEquivFun_repr_apply]
    change p (b.equivFun (e.symm (e x)) i) = _
    rw [e.symm_apply_apply, Module.Basis.equivFun_apply]
  have hb (i : Fin d) : e (b i) = b' i := by
    apply b'.repr.injective
    ext j
    rw [hcoord, Module.Basis.repr_self, Module.Basis.repr_self]
    simp [Finsupp.single_apply, apply_ite]
  exact ⟨b', restrictionOver_map b b' p.toRingHom e.toRingHom hb hcoord⟩

set_option maxHeartbeats 10000000 in
/-- The two local inputs at the inert places suffice for detection after globalization. -/
theorem kappaRestrictionOrbitalDetection_of_localInputs
    (hTest : KappaUnramifiedCuspidalTestStatement.{0})
    (hRestr : KappaTrivialCentralizerRestrictionStatement.{0, 0}) :
    KappaRestrictionOrbitalDetectionStatement.{u, v, uV} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ d m hσ hm b κ hκ hker mu _ φ hVan U hU hUne hReg hNonzero
  classical
  let := LocalFieldTopology.generalLinear_t2Space F (m * d)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  let : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  obtain ⟨K, L, _, _, _, _, _, σK, hcyc, _, ⟨v₀, p, e, hp, hp', he, _, hec, hec'⟩,
      _, hInert⟩ := cyclicFieldGlobalization F E σ d hσ (Field.toIsField E)
  let : Module.Finite K L := hcyc.1
  obtain ⟨hGal, hGen⟩ := hcyc.isGalois_and_zpowers
  let : IsGalois K L := hGal
  let : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σK, eq_top_iff.mpr fun s _ => hGen s⟩
  let bK := (Module.finBasis K L).reindex (finCongr hcyc.2.1)
  obtain ⟨ξ, hξ, hξ₀⟩ := exists_normKernelCharacter_of_completion v₀ p e he κ hker
  let χ := finiteOrderCircleCharacter ξ hcyc.pos (normKernelCharacter_pow_eq_one hξ bK)
  have hχ (a : IdeleClasses K) : Circle.toUnits (χ a) = ξ a :=
    toUnits_finiteOrderCircleCharacter _ _ _ _
  let ω := adelicClassDeterminantWeight (n := m * d) χ
  have hGood := HeckeCharacter.cyclicNormKernelUnramifiedOrder K L ξ hξ
  let S := (Filter.mem_cofinite.mp hGood).toFinset
  have hUnramified (w : Global.FinitePlace K) (hw : w ∉ S) : ξ.IsUnramifiedAt w := by
    have hGoodAt := fun h => hw ((Set.Finite.mem_toFinset _).mpr h)
    exact (Classical.not_not.mp hGoodAt).1
  obtain ⟨v₁, hv₁, _, hprime₁⟩ := hInert (insert v₀ S) 0
  obtain ⟨v₂, hv₂, _, hprime₂⟩ := hInert (insert v₀ (insert v₁ S)) 0
  simp only [Finset.mem_insert, not_or] at hv₁ hv₂
  obtain ⟨W₁, g₁, f₁, hW₁, hn₁, hcusp₁, hOrb₁⟩ :=
    exists_kappaInertAuxiliaryWindow hTest hRestr hcyc hm bK hξ χ hχ v₁
      (hUnramified v₁ hv₁.2) hprime₁
  obtain ⟨W₂, _, _, hW₂, hn₂, _, hOrb₂⟩ :=
    exists_kappaInertAuxiliaryWindow hTest hRestr hcyc hm bK hξ χ hχ v₂
      (hUnramified v₂ hv₂.2.2) hprime₂
  let eGL : GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v₀)) ≃ₜ* GeneralLinear m E :=
    generalLinearRingEquiv e hec hec'
  have hn₀ : (eGL ⁻¹' U).Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    exact ⟨eGL.symm x, by simpa only [Set.mem_preimage, eGL.apply_symm_apply] using hx⟩
  obtain ⟨t, ht₀, ht₁, ht₂⟩ := exists_rationalGL_mem_three_finite_places K L m
    v₀ v₁ v₂ (Ne.symm hv₁.1) (Ne.symm hv₂.1) (Ne.symm hv₂.2.1)
    (hU.preimage eGL.continuous) hW₁ hW₂ hn₀ hn₁ hn₂
  let n := m * d
  let G := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
  let q := (GeneralLinearGroupPoints.rationalEquiv K n).symm (restrictionEmbedding bK m t)
  let qA := rational K G q
  have hRestrict (w : Global.FinitePlace K) :
      restrictionOver (bK.baseChange (w.adicCompletion K)) m (upperRationalLocalGL K L m w t) =
        Matrix.GeneralLinearGroup.map (algebraMap K (w.adicCompletion K))
          (restrictionEmbedding bK m t) :=
    restrictionOver_baseChange bK t
  have hLoc (w : Global.FinitePlace K) :
      localMatrixHomeomorph K n w (atPlace K G (.inr w) qA) =
        restrictionOver (bK.baseChange (w.adicCompletion K)) m
          (upperRationalLocalGL K L m w t) := by
    have hcoord :
        localMatrixHomeomorph K n w (atPlace K G (.inr w) qA) =
          GlobalizationTensor.finiteComponent K n w (GeneralLinearGroupPoints.adelicHomeomorph K n qA) :=
      (GlobalizationTensor.finiteComponent_adelicHomeomorph K n w qA).symm
    rw [hcoord, hRestrict]
    change FiniteAdelicGL.localProjection K n w
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n (rational K G q))) = _
    rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, localProjection_finite_rational,
      MulEquiv.apply_symm_apply]
  have hRE : IsRegularElliptic (FiniteAdelicGL.localProjection K n v₂
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n qA))) := by
    change IsRegularElliptic (FiniteAdelicGL.localProjection K n v₂
      (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n (rational K G q))))
    rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, localProjection_finite_rational,
      MulEquiv.apply_symm_apply, ← hRestrict]
    exact (hOrb₂ _ ht₂).1
  have hRS : IsRegularSemisimple (restrictionEmbedding bK m t) := by
    apply isRegularSemisimple_of_map (L := v₂.adicCompletion K)
    rw [← hRestrict]
    exact (hOrb₂ _ ht₂).1.isRegularSemisimple
  have hωq (g : AdelicGroupPoints K G) (hg : Commute g qA) : ω g = 1 :=
    adelicClassDeterminantWeight_eq_one_of_commute hξ χ hχ bK t hRS g hg
  let P (w : Global.FinitePlace K) := PlaceGroupPoints K G (.inr w)
  let : ∀ w, MeasurableSpace (P w) := fun _ => borel _
  let : ∀ w, BorelSpace (P w) := fun _ => ⟨rfl⟩
  have (w : Global.FinitePlace K) : T2Space (FiniteLocalGL K n w) :=
    LocalFieldTopology.generalLinear_t2Space (w.adicCompletion K) n
  have (w : Global.FinitePlace K) : LocallyCompactSpace (FiniteLocalGL K n w) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace (w.adicCompletion K) n
  have (w : Global.FinitePlace K) : TotallyDisconnectedSpace (FiniteLocalGL K n w) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (w.adicCompletion K) n
  let : MeasurableSpace (FiniteLocalGL K n v₁) := borel _
  let : BorelSpace (FiniteLocalGL K n v₁) := ⟨rfl⟩
  let ℓ (w : Global.FinitePlace K) := localMatrixHomeomorph K n w
  let : LocallyCompactSpace (P v₀) := (ℓ v₀).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : TotallyDisconnectedSpace (P v₀) := (ℓ v₀).toHomeomorph.symm.totallyDisconnectedSpace
  let ωv (w : Global.FinitePlace K) := ω.toMonoidHom.comp (ofPlace K G (.inr w))
  -- The distinguished restriction in the specified local basis.
  obtain ⟨b', hb'⟩ := exists_basis_map_restriction (m := m) p e he (bK.baseChange (v₀.adicCompletion K))
  let j₀ := generalLinearRingEquiv (n := n) p hp hp'
  let c₀ := j₀.trans (conjugationContinuousMulEquiv (basisChange b b' m))
  let a₀ := ((ℓ v₀).trans c₀).symm
  let δ₀ := restrictionEmbedding b m (eGL (upperRationalLocalGL K L m v₀ t))
  let Φ₀ := Hecke.TestFunction.pullback c₀.toHomeomorph φ
  have hpoint₀ : a₀ δ₀ = atPlace K G (.inr v₀) qA := by
    apply a₀.symm.injective
    rw [a₀.symm_apply_apply]
    change _ = c₀ (localMatrixHomeomorph K n v₀ (atPlace K G (.inr v₀) qA))
    rw [hLoc]
    have hmap := hb' (upperRationalLocalGL K L m v₀ t)
    change restrictionOver b' m (eGL _) = j₀ _ at hmap
    change restrictionEmbedding b m _ = conjugationContinuousMulEquiv (basisChange b b' m) _
    exact (restrictionEmbedding_eq_basisChange b b' _).trans
      (congrArg (conjugationContinuousMulEquiv (basisChange b b' m)) hmap)
  have hdet₀ (x : FiniteLocalGL K n v₀) :
      GeneralLinear.determinant (c₀ x) = Units.map p.toMonoidHom (GeneralLinear.determinant x) := by
    change GeneralLinear.determinant (conjugationContinuousMulEquiv (basisChange b b' m) (j₀ x)) = _
    rw [determinant_conjugationContinuousMulEquiv]
    apply Units.ext
    exact (p.map_det x.val).symm
  have ha₀ (x : GeneralLinear n F) : ωv v₀ (a₀ x) = κ (GeneralLinear.determinant x) := by
    obtain ⟨y, rfl⟩ := a₀.symm.surjective x
    rw [a₀.apply_symm_apply]
    change adelicClassDeterminantWeight χ (ofPlace K G (.inr v₀) y) =
      κ (GeneralLinear.determinant (c₀ (ℓ v₀ y)))
    rw [adelicClassDeterminantWeight_ofPlace, hdet₀]
    apply circleToUnits_injective
    rw [hχ]
    exact hξ₀ _
  have hOrbLoc₀ := weightedLocalOrbitalNonvanishingAt_of_matrixEquiv v₀ a₀ κ (ωv v₀) ha₀
    δ₀ (hReg _ ht₀) φ (hNonzero _ ht₀)
  rw [hpoint₀] at hOrbLoc₀
  -- At the first inert place the cuspidal function is pulled back by conjugation.
  let κ₁ := (χ.comp (finiteClassInclusion K v₁)).toMonoidHom
  let c₁ := conjugationContinuousMulEquiv g₁
  let a₁ := ((ℓ v₁).trans c₁).symm
  let δ₁ := c₁ (restrictionOver (bK.baseChange (v₁.adicCompletion K)) m
    (upperRationalLocalGL K L m v₁ t))
  let Φ₁ := Hecke.TestFunction.pullback c₁.toHomeomorph f₁
  have hcusp : HasVanishingConstantTerms (Φ₁ : FiniteLocalGL K n v₁ → ℂ) :=
    (hcusp₁.comp_mul_right g₁⁻¹).comp_mul_left g₁
  have hpoint₁ : a₁ δ₁ = atPlace K G (.inr v₁) qA := by
    apply a₁.symm.injective
    rw [a₁.symm_apply_apply]
    change _ = c₁ (localMatrixHomeomorph K n v₁ (atPlace K G (.inr v₁) qA))
    rw [hLoc]
  have ha₁ (x : FiniteLocalGL K n v₁) : ωv v₁ (a₁ x) = κ₁ (GeneralLinear.determinant x) := by
    obtain ⟨y, rfl⟩ := a₁.symm.surjective x
    rw [a₁.apply_symm_apply]
    change adelicClassDeterminantWeight χ (ofPlace K G (.inr v₁) y) =
      χ (finiteClassInclusion K v₁ (GeneralLinear.determinant (c₁ (ℓ v₁ y))))
    rw [adelicClassDeterminantWeight_ofPlace, determinant_conjugationContinuousMulEquiv]
  have hOrbLoc₁ := weightedLocalOrbitalNonvanishingAt_of_matrixEquiv v₁ a₁ κ₁ (ωv v₁) ha₁
    δ₁ (hOrb₁ _ ht₁).2.1.isRegularSemisimple f₁ (hOrb₁ _ ht₁).2.2
  rw [hpoint₁] at hOrbLoc₁
  -- The finite order gives an open local kernel, and the transported measure is Haar.
  let ζ := (ξ.finiteComponent v₀).comp (GeneralLinear.determinantContinuous.comp
    (ContinuousMonoidHom.toContinuousMonoidHom (ℓ v₀)))
  let : NeZero d := ⟨hcyc.pos.ne'⟩
  let ζf := ζ.toMonoidHom.codRestrict (rootsOfUnity d ℂ)
    (fun y => (mem_rootsOfUnity d (ζ y)).mpr (normKernelCharacter_pow_eq_one hξ bK _))
  let J : OpenSubgroup (P v₀) := ⟨ζf.ker, by
    change IsOpen (ζf ⁻¹' {1})
    exact (isOpen_discrete _).preimage (ζ.continuous.subtype_mk _)⟩
  have hJ (y : P v₀) (hy : y ∈ J) : ω (ofPlace K G (.inr v₀) y) = 1 := by
    apply circleToUnits_injective
    change Circle.toUnits (adelicClassDeterminantWeight χ (ofPlace K G (.inr v₀) y)) = _
    rw [adelicClassDeterminantWeight_ofPlace, hχ, map_one]
    exact congrArg Subtype.val (show ζf y = 1 from hy)
  let dv := mu.map a₀
  let : dv.IsHaarMeasure := a₀.isHaarMeasure_map mu
  -- The split center and the weighted detection theorem.
  let T := Gm (Spec (CommRingCat.of K))
  let i : T.toGrp ⟶ G := GroupScheme.GeneralLinear.scalarTorus (Fin n) (CommRingCat.of K)
  have hn : 0 < n := Nat.mul_pos hm hcyc.pos
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG := isConnectedReductive_generalLinear K (Fin n)
  have hs := GroupScheme.GeneralLinear.scalarTorus_isSplitComponent (n := Fin n) K
  have hi : Function.Injective (characterRestrict i) :=
    characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hs
  let : (characterRestrict i).range.FiniteIndex := hs.finiteIndex_range_characterRestrict hG
  let : (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
    normOneHaarRightInvariant K G hG.smooth hG.connectedSpace
  let eT := splitTorus.gmIso (Spec (CommRingCat.of K))
  have hc : IsCentral i := hs.isCentralSplitTorus.2
  have hωΓ := adelicClassDeterminantWeight_eq_one_of_positiveRational hcyc.pos
    (normKernelCharacter_pow_eq_one hξ bK) χ hχ T i hi PUnit eT
  refine weightedGlobalDetection_false K n hn parabolicDynamic hG T i hi PUnit eT hc
    ω.toMonoidHom ω.continuous hωΓ v₀ v₁ v₂ (Ne.symm hv₁.1) (Ne.symm hv₂.1) (Ne.symm hv₂.2.1)
    q hRE hωq Φ₀ Φ₁ hcusp hOrbLoc₀ hOrbLoc₁ dv ⟨J, hJ⟩ ?_
  intro V _ _ π hπ hI A hA hcov
  exact kappaTwistedDistribution_eq_zero_of_transport a₀ κ (ωv v₀) ha₀ mu φ hVan V π hπ hI A hA hcov

/-- Irreducible character-twisted traces detect orbital integrals on restricted matrices. -/
theorem kappaRestrictionOrbitalDetection : KappaRestrictionOrbitalDetectionStatement.{u, v, uV} :=
  kappaRestrictionOrbitalDetection_of_localInputs
    kappaUnramifiedCuspidalTest.{0} kappaTrivialCentralizerRestriction.{0, 0}

end Langlands.BaseChange
