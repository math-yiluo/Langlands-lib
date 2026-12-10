import Langlands.Global.AdelicRelativeSpectralTransformSum

/-! # Density of smooth compactly supported families on the relative parameters -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

/-- A nonzero continuous compactly supported function has positive `L²` norm for every nonzero
finite multiple of `spectralMeasure`. -/
theorem integral_norm_sq_smul_spectralMeasure_pos {n : ℕ} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) {b : (Fin n → ℝ) → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b)
    {x : Fin n → ℝ} (hx : b x ≠ 0) : 0 < ∫ z, ‖b z‖ ^ 2 ∂(c • spectralMeasure n) := by
  have h1 : IsFiniteMeasureOnCompacts (spectralMeasure n) := by
    unfold spectralMeasure
    refine IsFiniteMeasureOnCompacts.smul _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ?_))
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : (spectralMeasure n).IsOpenPosMeasure := by
    unfold spectralMeasure
    exact Measure.isOpenPosMeasure_smul _
      (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top))
  have : IsFiniteMeasureOnCompacts (c • spectralMeasure n) :=
    IsFiniteMeasureOnCompacts.smul (spectralMeasure n) hc
  have : (c • spectralMeasure n).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul _ hc0
  have hf : Continuous (fun z => ‖b z‖ ^ 2) := hb.norm.pow 2
  have hfc : HasCompactSupport (fun z => ‖b z‖ ^ 2) :=
    hbc.comp_left (g := fun t : ℂ => ‖t‖ ^ 2) (by simp)
  have hfx : ‖b x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf hfc ?_ hfx
  exact fun z => sq_nonneg ‖b z‖

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- In a complete subspace `L` of an inner product space, a set `T ⊆ L` such that only `0` is
orthogonal to all of `T` spans a dense subspace of `L`. -/
theorem topologicalClosure_span_eq_top_of_orthogonal (L : Submodule ℂ E) [CompleteSpace L]
    (T : Set L) (h : ∀ Ψ : L, (∀ Φ ∈ T, inner ℂ (Φ : E) (Ψ : E) = 0) → Ψ = 0) :
    (Submodule.span ℂ T).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun Ψ hΨ =>
    h Ψ fun Φ hΦ => by
      have h1 : inner ℂ Φ Ψ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hΦ) hΨ
      exact h1)

/-- If `T ⊆ L` spans a dense subspace of `L` and `x ∈ L` is orthogonal to all of `T`, then
`⟪x, x⟫ = 0`. -/
theorem inner_self_eq_zero_of_dense (L : Submodule ℂ E) (T : Set L)
    (hd : (Submodule.span ℂ T).topologicalClosure = ⊤) (x : L)
    (h : ∀ Φ ∈ T, inner ℂ (Φ : E) (x : E) = 0) : inner ℂ (x : E) (x : E) = 0 := by
  have hx : x ∈ (ℂ ∙ x)ᗮ := (hd.ge.trans (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 fun Φ hΦ => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h Φ hΦ))
    (Submodule.isClosed_orthogonal _))) Submodule.mem_top
  have h1 : inner ℂ x x = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 hx
  exact h1

end Hilbert

set_option maxHeartbeats 1000000

section Density

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  {A : I → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  [∀ i, IsAffine (U i).X.left]
  {p : ∀ i, P i ⟶ G} [∀ i, IsClosedImmersion (p i).hom.hom.left]
  {iU : ∀ i, U i ⟶ P i} {l : ∀ i, M i ⟶ P i}
  [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left]
  {a : ∀ i, (A i).toGrp ⟶ M i} {r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i)}
  [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
  [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
  {π : ∀ i, P i ⟶ M i} {K : Subgroup (AdelicGroupPoints F G)} {N d : ℕ}
  {μM : ∀ i, Measure (AdelicGroupPoints F (M i))} [∀ i, (μM i).IsHaarMeasure]
  {n : I → ℕ} {e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  {β : ∀ i, (Fin (n i) → ℝ) → ℝ}
  {nG : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G} {κ : ℝ≥0}
  {m : I → ℕ} {er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)}
  {T : I → I → Type} [∀ i i', Fintype (T i i')]
  {w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
  {cw : ∀ i i', T i i' → (M i' ⟶ M i)}
  {τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)}

set_option synthInstance.maxHeartbeats 400000 in
/-- **Density of smooth compactly supported families on the relative parameters.** The
Weyl-compatible families on the relative parameters spanned by smooth compactly supported
families are dense. If `Ψ` is orthogonal to all of them, then for a bump `b` on the central
coordinates the lift `L_b Ψ` is orthogonal to every smooth compactly supported family of Arthur,
since almost every slice of such a family is a smooth compactly supported Weyl-compatible family
on the relative parameters; by Arthur's density `L_b Ψ = 0`, hence `Ψ = 0`. -/
theorem relativeSmoothCompactFamily_dense (hA : ∀ i, IsSplitTorus (A i).toGrp)
    (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp) (hG : IsConnectedReductive G)
    (hU : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i))
    (hiso : ∀ i, IsIso (subgroupMultiplication (l i) (iU i))) (hπ : ∀ i, l i ≫ π i = 𝟙 (M i))
    (hK : ∀ i, IsIwasawaCompact (p i) K) (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hμ : ∀ i, IsIwasawaCompatibleMeasure K (hK i).isCompact (p i) (iU i) (l i) (μM i))
    (hβ : ∀ i, Continuous (β i) ∧ HasCompactSupport (β i) ∧ (∀ y, 0 ≤ β i y) ∧
      ∫ y, β i y = 1)
    (hκ : κ ≠ 0) (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
    (hwc : ∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t))
    (hinj : ∀ i i', Function.Injective (fun t => weylParameter (l i) (cw i i' t) (π i')))
    (hsurj : ∀ i i', ∀ s ∈ weylParameterSet (p i) (l i) (p i') (l i') (π i'),
      ∃ t, weylParameter (l i) (cw i i' t) (π i') = s)
    (hτrel : ∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
      realWeylParameter (l i) (cw i i' t) (π i') (er i y))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i'))
    (hMop : ∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i)
      (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
      (e i) (e i') (β i) (β i') (Mop i i' t)) :
    (Submodule.span ℂ {Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
        (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop |
      ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
        (fun i => ∑ i', Fintype.card (T i i')) κ k v c Φ.1}).topologicalClosure = ⊤ := by
  -- `obtain`, `cases` and `subst` are avoided: type checking their motives on this goal times out.
  have hC := completeSpace_relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
    (fun i => ∑ i', Fintype.card (T i i')) hκ T er τ hτ Mop
  refine topologicalClosure_span_eq_top_of_orthogonal _ _ fun Ψ horth => ?_
  have hbs : ContDiff ℝ (⊤ : ℕ∞) (spectralBump nG).1 := (spectralBump nG).2.1
  have hbc : HasCompactSupport (spectralBump nG).1 := (spectralBump nG).2.2.1
  have hb : MemLp (spectralBump nG).1 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG) :=
    memLp_smul_spectralMeasure (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hκ)) hbs.continuous
      hbc
  have hwA : ∀ i i' t, MeasurePreserving
      (fun x => (e i').symm (realWeylParameter (l i) (cw i i' t) (π i') (e i x))) volume volume :=
    fun i i' t => relativeChart_weyl_measurePreserving (r i) (r i') hG (hchart i) (hchart i')
      (hπ i') (hwc i i' t) (hτrel i i' t) (hτ i i' t)
  have hAr := (spectralTransform F G I P M U A p iU l a r hA hT π hG hU hiso hπ K hK rho hsmooth
    hcalc hKmax hrho μM hμ n e β hβ T w cw hwc hinj hsurj hwA).2 Mop hMop
  have hd := hAr.choose_spec.1
  have hmem := relativeFamilyLift_mem_symmetricFamilySpace hK rho hsmooth hcalc iU μM β _ r hG
    hA hT hU hiso hπ hKmax hrho hchart hκ hwc hτrel hτ Mop hMop hb Ψ.1 Ψ.2
  have hkey : ∀ Φ : symmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β
      (fun i => ∑ i', Fintype.card (T i i')) T cw π hwA Mop,
      (∃ k v c, IsSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β
        (fun i => ∑ i', Fintype.card (T i i')) k v c Φ.1) →
      inner ℂ Φ.1 (relativeFamilyLift hK rho hsmooth hcalc iU μM β _ r hG hchart hκ hb Ψ.1) = 0 :=
    fun Φ hΦ => by
    have hsc := hΦ.choose_spec.choose_spec.choose_spec
    have hS := ae_relativeSlice_isRelativeSmoothCompactFamily hK rho hsmooth hcalc iU μM β _ r hG
      (m := m) (er := er) hchart hκ Φ.1 hsc
    have hW := ae_relativeSlice_mem_relativeSymmetricFamilySpace hK rho hsmooth hcalc iU μM β _
      r hG hA hT hU hiso hπ hKmax hrho hchart hκ hwc hτrel hτ Mop hMop hwA Φ.1 Φ.2
    exact inner_relativeFamilyLift_eq_zero_of_slices hK rho hsmooth hcalc iU μM β _ r hG hchart
      hκ hb Φ.1 Ψ.1 (by
        filter_upwards [hS, hW] with z hz1 hz2 S hSz
        exact horth ⟨S, hz2 S hSz⟩ ⟨_, _, _, hz1 S hSz⟩)
  have h0 := (inner_relativeFamilyLift hK rho hsmooth hcalc iU μM β _ r hG hchart hκ hb Ψ.1
    Ψ.1).symm.trans (inner_self_eq_zero_of_dense _ _ hd ⟨_, hmem⟩ hkey)
  have hpos := integral_norm_sq_smul_spectralMeasure_pos
    (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top) (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hκ))
    hbs.continuous hbc (x := 0) (by rw [(spectralBump nG).2.2.2]; exact one_ne_zero)
  have h1 := (mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 hpos.ne')
  exact Submodule.coe_eq_zero.1 (inner_self_eq_zero.1 h1)

end Density

end Langlands.Global
