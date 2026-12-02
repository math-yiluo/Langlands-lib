import Langlands.BaseChange.CompactCharacterBound.PointwiseDescent
import Langlands.BaseChange.CompactCharacterBound.DiscriminantComparison
import Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.TwistedCharacter.SemisimpleDensityRecovery

/-! # Harish-Chandra's compact discriminant bound from the Lie algebra bound -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis JacquetLanglands Set Function
  _root_.Topology
open scoped SemidirectProduct

/-- Character values transport along an equality of representations. -/
theorem hasCharacterValue_of_eq {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [AddCommGroup V] [Module ℂ V] {ρ₀ ρ₁ : Representation ℂ G V} (h₀ : IsAdmissible ρ₀)
    {h₁ : IsAdmissible ρ₁} (heq : ρ₀ = ρ₁) {g : G} {c : ℂ} (h : HasCharacterValue ρ₁ h₁ g c) :
    HasCharacterValue ρ₀ h₀ g c := by
  subst heq
  exact h

/-- The component group of order one is trivial. -/
theorem cyclicComponent_one_eq_one (c : CyclicComponent 1) : c = 1 :=
  Multiplicative.toAdd.injective (Subsingleton.elim (α := Fin 1) _ _)

/-- In a semidirect product by the component group of order one, every element comes from the
normal factor. -/
theorem inl_left_eq_of_cyclicComponent_one {G : Type*} [Group G]
    {φ : CyclicComponent 1 →* MulAut G} (x : G ⋊[φ] CyclicComponent 1) :
    SemidirectProduct.inl x.left = x :=
  SemidirectProduct.ext rfl (by
    rw [SemidirectProduct.right_inl]
    exact (cyclicComponent_one_eq_one _).symm)

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- Near an adjoint semisimple point `s` of the degree-one cyclic extension of `GL_n(F)`, the
weighted character values `‖c‖ |D(g)|^{1/2}` of `ρ` are bounded. The character of `ρ`, extended
to the degree-one cyclic extension, is descended at `s`; the weighted bound for the descended
distribution and the comparison of the Weyl discriminant with the centralizer discriminant give
the bound. -/
theorem exists_nhds_characterBound.{u, uV} (hL : LieAlgebraFourierBoundStatement.{u, u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [IsTopologicalGroup
      (CyclicGLSemidirect (1 : F ≃ₐ[F] F) (isCyclicAlgebra_one (F := F)).pow_eq_one n)]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (s : CyclicGLSemidirect (1 : F ≃ₐ[F] F) (isCyclicAlgebra_one (F := F)).pow_eq_one n)
    (hs : IsCyclicGLSemisimple s) :
    ∃ O ∈ 𝓝 s, ∃ C : ℝ, ∀ g : GeneralLinear n F,
      (SemidirectProduct.inl g :
        CyclicGLSemidirect (1 : F ≃ₐ[F] F) (isCyclicAlgebra_one (F := F)).pow_eq_one n) ∈ O →
      ∀ c : ℂ, HasCharacterValue ρ hρ g c →
        ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤ C := by
  let hE := isCyclicAlgebra_one (F := F)
  let Mat := Matrix (Fin n) (Fin n) F
  let G := GeneralLinear n F
  let H := CyclicGLSemidirect (1 : F ≃ₐ[F] F) hE.pow_eq_one n
  -- the degree-one cyclic extension of `ρ`
  let θ := entrywiseAut (1 : F ≃ₐ[F] F) n
  let hθ := entrywiseAut_pow_eq_one (1 : F ≃ₐ[F] F) hE.pow_eq_one n
  have hB : (1 : Module.End ℂ V) ^ 1 = 1 := one_pow 1
  have hcov (g : G) : (1 : Module.End ℂ V) * ρ g = ρ (θ g) * 1 := by
    rw [one_mul, mul_one, entrywiseAut_one_apply]
  let π : Representation ℂ H V := cyclicExtension θ hθ ρ 1 hB hcov
  let i : G →* H := SemidirectProduct.inl
  have hi : IsOpenEmbedding i := SemidirectProduct.isOpenEmbedding_inl _
  have hres : π.comp i = ρ := MonoidHom.ext (cyclicExtension_inl θ hθ ρ 1 hB hcov)
  have hρ' : IsAdmissible (π.comp i) := hres.symm ▸ hρ
  have hπ : IsAdmissible π := isAdmissible_of_comp_openEmbedding i hi π hρ'
  have hπirr : π.IsIrreducible := cyclicExtension_irreducible θ hθ ρ 1 hB hcov hirr
  -- analytic structures, as in the descent statements
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  let hMatC : @CompleteSpace Mat PseudoMetricSpace.toUniformSpace := complete_of_proper
  let : TotallyDisconnectedSpace Mat :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → F))
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : SecondCountableTopology G :=
    generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := F) n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let ν : Measure H := Measure.haar
  let α := cyclicAdjointAlgEquiv s
  let S := adjointFixedAlgebra α
  let U := adjointConjugationDomain α
  let j := translatedCosetEmbedding i s
  have hj : IsOpenEmbedding j := isOpenEmbedding_translatedCoset i hi s
  let μ := ν.comap j
  let : μ.IsHaarMeasure := isHaarMeasure_comap_translatedCoset i hi s ν
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have hU : IsOpen U := @isOpen_adjointConjugationDomain F Mat _ _ _ _ hMatC _ α
  let : ProperSpace S := FiniteDimensional.proper F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  -- the semisimple descent at `s`
  obtain ⟨ρS, P, T, T₀, C, hC, h0, hCU, hP, hT, hInv, hSupp, hAgree⟩ :=
    cyclicGLSemisimpleDescent F F 1 1 n hE π hπ s hs ν
  let : ρS.measure.IsAddHaarMeasure := ρS.isAddHaar
  let ξ := ρS.measure.comap (Subtype.val : U → S)
  let : IsFiniteMeasureOnCompacts ξ := IsFiniteMeasureOnCompacts.comap' ρS.measure
    continuous_subtype_val hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : ξ.IsOpenPosMeasure := IsOpenPosMeasure.comap ρS.measure hU.isOpenEmbedding_subtypeVal
  -- `α` is conjugation by the matrix component of `s`
  let s₀ : G := s.left
  have hs₀ : i s₀ = s := inl_left_eq_of_cyclicComponent_one s
  have hαform : ∀ X : Mat, α X = s₀.val * X * s₀⁻¹.val := by
    intro X
    have hτ : cyclicPowerHom (1 : F ≃ₐ[F] F) hE.pow_eq_one s.right = 1 := by
      change (1 : F ≃ₐ[F] F) ^ s.right.toAdd.val = 1
      exact one_pow _
    change twistedMatrixConj (cyclicPowerHom (1 : F ≃ₐ[F] F) hE.pow_eq_one s.right) s.left X = _
    rw [hτ, twistedMatrixConj_apply]
    rfl
  have hα : Module.End.IsSemisimple α.toLinearMap := hs
  -- the discriminant comparison and the weighted bound for the descended distribution
  obtain ⟨V₀, hV₀, C₃, hC₃⟩ := weylDiscriminantExpComparison F n s₀ α hαform hα
  obtain ⟨Y, hYo, hY0, hYC, Cb, hYb⟩ := cyclicDescendedLocalBound hL F F 1 1 n hE π hπ hπirr s hs
    ν ρS P T T₀ C hC h0 hCU hP hT hInv hSupp hAgree V₀ hV₀
  -- the neighbourhood of `s`
  let q := adjointConjugationOnUnits α
  have hval := isOpenEmbedding_generalLinearVal F F n
  have hq : Continuous q := hval.isEmbedding.continuous_iff.2 (by
    change Continuous (fun z : G × U => (q z).val)
    simp only [q, adjointConjugationOnUnits_val]
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨d, hd, _⟩ := @adjointConjugationMap_submersive F Mat _ _ _ _ hMatC _ α z.1 _ z.2.property
    let e : G × U → Mat × S := Prod.map Units.val Subtype.val
    have he : ContinuousAt e z := (hval.continuous.prodMap continuous_subtype_val).continuousAt
    change ContinuousAt (adjointConjugationMap α ∘ e) z
    exact hd.continuousAt.comp_of_eq he rfl)
  let y₀ : U := ⟨0, hCU h0⟩
  have hq₀ : q (1, y₀) = 1 := by
    apply Units.ext
    simp [q, y₀, adjointConjugationMap]
  have hO₁ : q '' (univ ×ˢ (Subtype.val ⁻¹' Y)) ∈ 𝓝 (q (1, y₀)) :=
    image_mem_nhds_of_isTestPushforward hP hq
      (isOpen_univ.prod (hYo.preimage continuous_subtype_val)) ⟨trivial, hY0⟩
  have hjs : j 1 = s := by
    change i 1 * s = s
    rw [map_one, one_mul]
  have hO : j '' (q '' (univ ×ˢ (Subtype.val ⁻¹' Y))) ∈ 𝓝 s := by
    have h := hj.isOpenMap.image_mem_nhds hO₁
    rwa [hq₀, hjs] at h
  refine ⟨_, hO, Real.sqrt (max C₃ 0) * Cb, ?_⟩
  rintro g ⟨x, ⟨z, ⟨-, hzY⟩, rfl⟩, hjx⟩ c hc
  -- transfer of the character value down to the descended distribution
  have h₁ : HasLocalValue ν (Character.distribution ν π hπ) (i g) c :=
    HasCharacterValue.hasLocalValue_of_openEmbedding i hi π hπ hρ'
      (hasCharacterValue_of_eq hρ' hres hc) ν
  rw [← hjx] at h₁
  have h₂ : HasLocalValue μ (translatedCosetDistribution i hi s (Character.distribution ν π hπ))
      (q z) c := HasLocalValue.comp_openEmbeddingTestExtension hj h₁
  have h₃ : HasLocalValue ξ T z.2 c := hasLocalValue_of_tensor hq hP hT h₂
  have h₄ : HasLocalValue ρS.measure T₀ (z.2 : S) c :=
    hasLocalValue_of_extendZero hU hC.isOpen hAgree (hYC hzY) h₃
  obtain ⟨Z, hZV, hZexp, hZb⟩ := hYb (z.2 : S) hzY
  have hcb : ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (UnitConjugation.adjointEta F Z)) ≤ Cb :=
    hZb c h₄
  -- the group element in exponential coordinates
  have hg : g = q z * s₀ := by
    apply hi.injective
    rw [map_mul, hs₀]
    exact hjx.symm
  have hmap : Units.map α.toMonoidHom z.1 = s₀ * z.1 * s₀⁻¹ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    exact hαform z.1.val
  let w : G := Units.map (adjointFixedAlgebra α).val.toMonoidHom z.2.property.1.unit
  have hqz : q z = z.1 * w * (s₀ * z.1 * s₀⁻¹)⁻¹ := by
    rw [← hmap]
    rfl
  have hgconj : g = z.1 * (w * s₀) * z.1⁻¹ := by
    rw [hg, hqz]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [inv_inv]
  have hw : w.val = ((NormedSpace.exp Z : S) : Mat) := by
    rw [sub_eq_iff_eq_add'.mp hZexp]
    change ((z.2.property.1.unit : Sˣ) : S).val = _
    rw [IsUnit.unit_spec]
  have hD : LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g) ≤
      max C₃ 0 * LocalField.residueNormalizedAbsoluteValue F (UnitConjugation.adjointEta F Z) := by
    rw [hgconj, weylDiscriminant_conj]
    refine (hC₃ Z hZV (w * s₀) (by rw [Units.val_mul, hw])).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc
    _ ≤ ‖c‖ * Real.sqrt (max C₃ 0 *
          LocalField.residueNormalizedAbsoluteValue F (UnitConjugation.adjointEta F Z)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (norm_nonneg _)
    _ = Real.sqrt (max C₃ 0) *
          (‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (UnitConjugation.adjointEta F Z))) := by
      rw [Real.sqrt_mul (le_max_right _ _)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcb (Real.sqrt_nonneg _)

/-- Near every point `x` of `GL_n(F)` the weighted character values `‖c‖ |D(g)|^{1/2}` of `ρ`
are bounded. Some conjugate `a x a⁻¹` lies near an adjoint semisimple point `s` of the degree-one
cyclic extension; the bound near `s`, conjugation invariance of character values and of the Weyl
discriminant give the bound near `x`. -/
theorem exists_nhds_characterBound_of_point.{u, uV} (hL : LieAlgebraFourierBoundStatement.{u, u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (x : GeneralLinear n F) :
    ∃ W ∈ 𝓝 x, ∃ C : ℝ, ∀ g ∈ W, ∀ c : ℂ, HasCharacterValue ρ hρ g c →
      ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)) ≤ C := by
  let hE := isCyclicAlgebra_one (F := F)
  let H := CyclicGLSemidirect (1 : F ≃ₐ[F] F) hE.pow_eq_one n
  have : IsTopologicalGroup H := cyclicGLSemidirect_isTopologicalGroup 1 hE.pow_eq_one n
  let i : GeneralLinear n F →* H := SemidirectProduct.inl
  have hi : Continuous i := (SemidirectProduct.isOpenEmbedding_inl _).continuous
  have hclosure : ∃ s ∈ closure (range fun a : H => a * i x * a⁻¹), IsCyclicGLSemisimple s := by
    let := LocalGalois.localNormedField F
    have := LocalGalois.localNormedField_complete F
    exact exists_isCyclicGLSemisimple_mem_conjugacyClosure hE.pos (i x)
  obtain ⟨s, hscl, hs⟩ := hclosure
  obtain ⟨O, hO, C, hC⟩ := exists_nhds_characterBound hL F n ρ hρ hirr s hs
  obtain ⟨_, haO, a, rfl⟩ := mem_closure_iff_nhds.1 hscl (interior O) (interior_mem_nhds.2 hO)
  have ha : i a.left = a := inl_left_eq_of_cyclicComponent_one a
  have hconj : Continuous fun y : GeneralLinear n F => i (a.left * y * a.left⁻¹) :=
    hi.comp ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨(fun y => i (a.left * y * a.left⁻¹)) ⁻¹' interior O,
    isOpen_interior.preimage hconj |>.mem_nhds ?_, C, ?_⟩
  · change i (a.left * x * a.left⁻¹) ∈ interior O
    rw [map_mul, map_mul, map_inv, ha]
    exact haO
  · intro g hg c hc
    have hc' := hc.conjugate a.left⁻¹
    rw [inv_inv] at hc'
    rw [← weylDiscriminant_conj a.left g]
    exact hC _ (interior_subset hg) c hc'

end Langlands.BaseChange.CompactCharacterBound

namespace Langlands.BaseChange

open CompactCharacterBound HarmonicAnalysis Set

/-- Harish-Chandra's compact discriminant bound for irreducible admissible characters of
`GL_n(F)` (`CompactCharacterDiscriminantBoundStatement`) follows from the local boundedness of
`|η|^{1/2} Θ` for Fourier transforms of invariant distributions on Lie algebras of unit groups of
semisimple algebras (`LieAlgebraFourierBoundStatement`). -/
def CompactCharacterBoundReductionStatement.{u, uV} : Prop :=
  LieAlgebraFourierBoundStatement.{u, u} → CompactCharacterDiscriminantBoundStatement.{u, uV}

/-- The reduction of Harish-Chandra's compact discriminant bound to the Lie algebra bound: the
local bounds near the points of a compact set are combined over a finite subcover. -/
theorem compactCharacterBoundReduction.{u, uV} : CompactCharacterBoundReductionStatement.{u, uV} := by
  intro hL F _ _ _ _ _ n
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ ρ hρ hirr K hK
  choose W hW C hC using
    exists_nhds_characterBound_of_point hL F n ρ hρ hirr
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover W fun x _ => hW x
  refine ⟨∑ x ∈ t, |C x|, ?_⟩
  intro g hg c _ hc
  obtain ⟨x, hxt, hgx⟩ := mem_iUnion₂.1 (hKt hg)
  exact (hC x g hgx c hc).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun y _ => abs_nonneg (C y)) hxt))

end Langlands.BaseChange
