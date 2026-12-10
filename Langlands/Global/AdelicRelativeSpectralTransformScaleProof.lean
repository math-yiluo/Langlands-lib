import Langlands.Global.AdelicRelativeSpectralTransformProof
import Langlands.Global.AdelicRelativeSpectralTransformWeylSymmetry
import Langlands.Global.AdelicRelativeSpectralTransformScaleFamilies
import Langlands.Global.AdelicRelativeSpectralTransformScaleCharts

/-! # The spectral transform for arbitrary coordinates

Proof of `RelativeSpectralTransformScaleStatement`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal InnerProductSpace

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic RestrictionSplitCentre

section Assembly

variable {H H' Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup Y]
  [InnerProductSpace ℂ Y] {S : Submodule ℂ H} {S' : Submodule ℂ H'}

/-- Let `D : H → H'` be a continuous linear map with continuous inverse `Dinv` mapping `S` into
`S'` and `S'` into `S`, and let `⟪x, y⟫ = σ ⟪D x, D y⟫` (`σ > 0`) for vectors `x, y ∈ S` with a
property `Sm`, where `Dinv` maps the vectors with `Sm'` to vectors with `Sm` and the vectors of
`S'` with `Sm'` span a dense subspace. Then the vectors of `S` with `Sm` span a dense subspace,
`√σ D` is an isometry `S → S'`, and composing it with an isometry `Ē'` on `S'` gives an isometry
on `S` with the same range. -/
theorem exists_linearIsometry_comp_transport (Ebar' : S' →ₗᵢ[ℂ] Y) (Sm : H → Prop)
    (Sm' : H' → Prop) (hd' : (Submodule.span ℂ {x : S' | Sm' x.1}).topologicalClosure = ⊤)
    (D : H →L[ℂ] H') (Dinv : H' →L[ℂ] H) (hDS : ∀ x ∈ S, D x ∈ S')
    (hDinvS : ∀ x ∈ S', Dinv x ∈ S) (hDD : ∀ x, Dinv (D x) = x) (hDD' : ∀ x, D (Dinv x) = x)
    (hSm : ∀ x, Sm' x → Sm (Dinv x)) {σ : ℝ} (hσ : 0 < σ)
    (hgram : ∀ x y, x ∈ S → y ∈ S → Sm x → Sm y → ⟪x, y⟫_ℂ = (σ : ℂ) * ⟪D x, D y⟫_ℂ) :
    ∃ Ebar : S →ₗᵢ[ℂ] Y,
      (Submodule.span ℂ {x : S | Sm x.1}).topologicalClosure = ⊤ ∧
      (∀ x : S, Ebar x = ((Real.sqrt σ : ℝ) : ℂ) • Ebar' ⟨D x, hDS x x.2⟩) ∧
      LinearMap.range Ebar.toLinearMap = LinearMap.range Ebar'.toLinearMap := by
  let DS : S →L[ℂ] S' := (D.comp S.subtypeL).codRestrict S' fun x => hDS x x.2
  let DinvS : S' →L[ℂ] S := (Dinv.comp S'.subtypeL).codRestrict S fun x => hDinvS x x.2
  have hDinvDS : ∀ x : S, DinvS (DS x) = x := fun x => Subtype.ext (hDD x)
  have hDDinvS : ∀ x : S', DS (DinvS x) = x := fun x => Subtype.ext (hDD' x)
  have hd : (Submodule.span ℂ {x : S | Sm x.1}).topologicalClosure = ⊤ :=
    topologicalClosure_span_eq_top_of_leftInverse _ _ DinvS DS hDinvDS
      (fun x hx => hSm x.1 hx) hd'
  have hdense : Dense (Submodule.span ℂ {x : S | Sm x.1} : Set S) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  let L : S →L[ℂ] S' := ((Real.sqrt σ : ℝ) : ℂ) • DS
  have hLA : ∀ x y : S, Sm x.1 → Sm y.1 → ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y hx hy
    have h := hgram x.1 y.1 x.2 y.2 hx hy
    have hσ' : ((Real.sqrt σ : ℝ) : ℂ) * ((Real.sqrt σ : ℝ) : ℂ) = (σ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hσ.le]
    calc ⟪L x, L y⟫_ℂ = (starRingEnd ℂ) ((Real.sqrt σ : ℝ) : ℂ) * ((Real.sqrt σ : ℝ) : ℂ) *
          ⟪DS x, DS y⟫_ℂ := by
          simp only [L, smul_apply, inner_smul_left, inner_smul_right]
          ring
      _ = ⟪x, y⟫_ℂ := by rw [Complex.conj_ofReal, hσ']; exact h.symm
  have h1 : ∀ x : S, Sm x.1 → ∀ y : S, ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x hx y
    have h := ContinuousLinearMap.ext_on hdense (f := (innerSL ℂ (L x)).comp L)
      (g := innerSL ℂ x) fun z hz => by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact hLA x z hx hz
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      DFunLike.congr_fun h y
  have h2 : ∀ x y : S, ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    have h := ContinuousLinearMap.ext_on hdense (f := (innerSL ℂ (L x)).comp L)
      (g := innerSL ℂ x) fun z hz => by
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        rw [← inner_conj_symm, h1 z hz x, inner_conj_symm]
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      DFunLike.congr_fun h y
  let Liso : S →ₗᵢ[ℂ] S' := LinearMap.isometryOfInner (L : S →ₗ[ℂ] S') h2
  have hsurj : LinearMap.range Liso.toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ⟨(((Real.sqrt σ : ℝ) : ℂ))⁻¹ • DinvS y, ?_⟩
    have hne : ((Real.sqrt σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsq.ne'
    change ((Real.sqrt σ : ℝ) : ℂ) • DS ((((Real.sqrt σ : ℝ) : ℂ))⁻¹ • DinvS y) = y
    rw [map_smul, hDDinvS, smul_inv_smul₀ hne]
  refine ⟨Ebar'.comp Liso, hd, fun x => ?_, ?_⟩
  · exact map_smul Ebar' _ (DS x)
  · exact LinearMap.range_comp_of_range_eq_top Ebar'.toLinearMap hsurj

/-- For `q_i, t_i > 0` there is `σ > 0` (`∑ i, q_i / t_i` for a nonempty index type) such that
`b_i = t_i a_i` and `b_i = q_i Z` for all `i`, with `Z = ∑ i, b_i`, give `∑ i, a_i = σ Z`. -/
theorem exists_pos_sum_eq_mul {I : Type*} [Fintype I] (q t : I → ℝ) (hq : ∀ i, 0 < q i)
    (ht : ∀ i, 0 < t i) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (a b : I → ℂ) (Z : ℂ), Z = ∑ i, b i → (∀ i, b i = (t i : ℂ) * a i) →
      (∀ i, b i = (q i : ℂ) * Z) → ∑ i, a i = (σ : ℂ) * Z := by
  classical
  by_cases hI : Nonempty I
  · refine ⟨∑ i, q i / t i, Finset.sum_pos (fun i _ => div_pos (hq i) (ht i))
      (@Finset.univ_nonempty _ _ hI), fun a b Z _ hab hb => ?_⟩
    have h : ∀ i, a i = ((q i / t i : ℝ) : ℂ) * Z := fun i => by
      have ht' : (t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ht i).ne'
      calc a i = (t i : ℂ)⁻¹ * ((t i : ℂ) * a i) := by rw [inv_mul_cancel_left₀ ht']
        _ = (t i : ℂ)⁻¹ * ((q i : ℂ) * Z) := by rw [← hab i, hb i]
        _ = ((q i / t i : ℝ) : ℂ) * Z := by push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_mul, Complex.ofReal_sum]
  · have : IsEmpty I := not_nonempty_iff.1 hI
    refine ⟨1, one_pos, fun a b Z hZ _ _ => ?_⟩
    rw [hZ, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, mul_zero]

end Assembly

set_option maxHeartbeats 1000000

section Weyl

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

variable {n' : I → ℕ} {e' : ∀ i, (Fin (n' i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  {β' : ∀ i, (Fin (n' i) → ℝ) → ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- **Components of Weyl-compatible families.** If every pair of parabolics is associate, then
`⟪Φ₁ i, Φ₂ i⟫ = (|Ω(P i, P i)| / n_i) ⟪Φ₁, Φ₂⟫` for smooth compactly supported Weyl-compatible
families `Φ₁, Φ₂` and every `i`. -/
theorem inner_apply_eq_card_div_mul_inner
    (hA : ∀ i, IsSplitTorus (A i).toGrp)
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
    (hκ : κ ≠ 0) (hsplit : IsSplitCentreChart hG eG κ)
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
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
      (e i) (e i') (β i) (β i') (Mop i i' t))
    (Φ₁ Φ₂ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ)
    (hm₁ : Φ₁ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop)
    (hm₂ : Φ₂ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop)
    {k₁ : I → ℕ} {v₁ : ∀ i, Fin (k₁ i) → AdelicGroupPoints F G → ℂ}
    {c₁ : ∀ i, Fin (k₁ i) → (Fin (m i) → ℝ) → ℂ}
    (hΦ₁ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ k₁ v₁ c₁ Φ₁)
    {k₂ : I → ℕ} {v₂ : ∀ i, Fin (k₂ i) → AdelicGroupPoints F G → ℂ}
    {c₂ : ∀ i, Fin (k₂ i) → (Fin (m i) → ℝ) → ℂ}
    (hΦ₂ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ k₂ v₂ c₂ Φ₂)
    (hne : ∀ i i', Nonempty (T i i')) (i : I) :
    inner ℂ (Φ₁ i) (Φ₂ i) = (((Fintype.card (T i i) : ℝ) /
      ((∑ i', Fintype.card (T i i') : ℕ) : ℝ) : ℝ) : ℂ) * inner ℂ Φ₁ Φ₂ := by
  have hCont := (eisensteinTruncationImaginaryInputs_of_uniformAsymptotics
    localTruncatedEisensteinFamilyUniformAsymptotics).2.1
  have hcont (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
      (hv : ∀ i j, IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i)
        (iU i) (l i) (v i j)) :
      ∃ (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
        (D : ∀ i, Set (ComplexCharacterParameter F (P i))),
        (∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i) ∧
        (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i)) ∧
        (∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
          E i j lam = (hK i).eisensteinSeries (v i j) lam) := by
    have h := fun i => hCont F G (P i) (M i) (U i) (A i) (p i) (iU i) (l i) (a i) (r i) (hA i)
      (hT i) hG (hU i) K (hK i) rho hsmooth hcalc hKmax hrho (k i) (v i) (hv i)
    choose E D hED using h
    exact ⟨E, D, fun i => (hED i).1, fun i => (hED i).2.1, fun i => (hED i).2.2⟩
  have hcardpos : (Fintype.card (T i i) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 (hne i i)).ne'
  have hnPpos : ((∑ i', Fintype.card (T i i') : ℕ) : ℝ) ≠ 0 := by
    have hle : Fintype.card (T i i) ≤ ∑ i', Fintype.card (T i i') :=
      Finset.single_le_sum (f := fun i' => Fintype.card (T i i')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    exact_mod_cast ((Fintype.card_pos_iff.2 (hne i i)).trans_le hle).ne'
  have key : ∀ (C Nn : ℝ) (x Z : ℂ), C ≠ 0 → Nn ≠ 0 → ((Nn / C : ℝ) : ℂ) * x = Z →
      x = ((C / Nn : ℝ) : ℂ) * Z := by
    intro C Nn x Z hC hN h
    rw [← h, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_comm, mul_comm C Nn,
      div_self (mul_ne_zero hN hC), Complex.ofReal_one, one_mul]
  refine (hcont k₁ v₁ hΦ₁.1).elim fun E₁ h₁ => h₁.elim fun D₁ hD₁ => ?_
  refine (hcont k₂ v₂ hΦ₂.1).elim fun E₂ h₂ => h₂.elim fun D₂ hD₂ => ?_
  have hB := integral_relativeTransformSum_eq_single hA hT hG hU hiso hπ hK rho hsmooth hcalc
    hKmax hrho hμ hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ₁ Φ₂ hm₁ hm₂ hΦ₁ E₁ D₁
    hD₁.1 hD₁.2.1 hD₁.2.2 hΦ₂ E₂ D₂ hD₂.1 hD₂.2.1 hD₂.2.2 hne i
  have hg := relativeTransformSum_gram hA hT hG hU hiso hπ hK rho hsmooth hcalc
    hKmax hrho hμ hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ₁ Φ₂ hm₁ hm₂ hΦ₁ E₁ D₁
    hD₁.1 hD₁.2.1 hD₁.2.2 hΦ₂ E₂ D₂ hD₂.1 hD₂.2.1 hD₂.2.2
  exact key _ _ _ _ hcardpos hnPpos (hB.symm.trans hg.2)


set_option synthInstance.maxHeartbeats 400000 in
/-- **Reduction to compatible coordinates.** Let `(e' i, β' i)` be coordinates and weights such
that the data with `e' i`, `β' i`, `κ` and operators `Mop'` satisfy the hypotheses of
`RelativeSpectralTransformStatement`, and let `J_i : H_{P i}(e i, β i) → H_{P i}(e' i, β' i)` be
mutually inverse maps with inverses `J'_i`, both the identity on functions, with
`⟪J_i x, J_i y⟫ = s_i ⟪x, y⟫` (`s_i > 0`) and `Mop' ∘ J = J ∘ Mop`. Then the conclusion of
`RelativeSpectralTransformScaleStatement` holds for the data with `e i`, `β i` and `Mop`. -/
theorem relativeSpectralTransformScale_of_transport
    (hA : ∀ i, IsSplitTorus (A i).toGrp)
    (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp) (hG : IsConnectedReductive G)
    (hU : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i))
    (hiso : ∀ i, IsIso (subgroupMultiplication (l i) (iU i))) (hπ : ∀ i, l i ≫ π i = 𝟙 (M i))
    (hK : ∀ i, IsIwasawaCompact (p i) K) (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (P₀ : GroupScheme (Spec (CommRingCat.of F))) [IsAffine P₀.X.left] (p₀ : P₀ ⟶ G)
    [IsClosedImmersion p₀.hom.hom.left] (hmin : IsMinimalParabolicSubgroup p₀)
    (hK₀ : IsIwasawaCompact p₀ K)
    (hP₀ : ∀ i, SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range (p i))
    (hμ : ∀ i, IsIwasawaCompatibleMeasure K (hK i).isCompact (p i) (iU i) (l i) (μM i))
    (hβ' : ∀ i, Continuous (β' i) ∧ HasCompactSupport (β' i) ∧ (∀ y, 0 ≤ β' i y) ∧
      ∫ y, β' i y = 1)
    (hκ : κ ≠ 0) (hsplit : IsSplitCentreChart hG eG κ)
    (hchart' : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e' i))
    (hwc : ∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t))
    (hinj : ∀ i i', Function.Injective (fun t => weylParameter (l i) (cw i i' t) (π i')))
    (hsurj : ∀ i i', ∀ s ∈ weylParameterSet (p i) (l i) (p i') (l i') (π i'),
      ∃ t, weylParameter (l i) (cw i i' t) (π i') = s)
    (hne : ∀ i i', Nonempty (T i i'))
    (hτrel : ∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
      realWeylParameter (l i) (cw i i' t) (π i') (er i y))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i'))
    (Mop' : ∀ i i', T i i' → (Fin (n' i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e' i)
          (β' i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e' i') (β' i'))
    (hMop' : ∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i)
      (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
      (e' i) (e' i') (β' i) (β' i') (Mop' i i' t))
    (J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i))
    (J' : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e i) (β i))
    {s : I → ℝ} (hs : ∀ i, 0 < s i) (hJ : ∀ i x y, ⟪J i x, J i y⟫_ℂ = (s i : ℂ) * ⟪x, y⟫_ℂ)
    (hJJ' : ∀ i x, J' i (J i x) = x) (hJ'J : ∀ i x, J i (J' i x) = x)
    (hJid : ∀ i h, ⇑(J i h : Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β'
        i)))
      =ᵐ[inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i)] ⇑(h : Lp ℂ 2
          (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i))))
    (hle : ∀ i, ae (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i)) ≤ ae
        (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)))
    (hJ'id : ∀ i h, ⇑(J' i h : Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β
        i)))
      =ᵐ[inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)] ⇑(h : Lp ℂ 2
          (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i))))
    (hle' : ∀ i, ae (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)) ≤ ae
        (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i)))
    (hrel : ∀ i i' t (v : RealCharacterParameter F (P i)) h,
      Mop' i i' t ((e' i).symm v) (J i h) = J i' (Mop i i' t ((e i).symm v) h)) :
    ∃ κs : ℝ, 0 < κs ∧
    ∃ Ebar : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1 one_ne_zero T er τ hτ Mop →ₗᵢ[ℂ] Lp ℂ 2
          (canonicalMeasure F G),
      (Submodule.span ℂ {Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1 one_ne_zero T er τ hτ Mop |
            ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m (fun i => ∑
                i', Fintype.card (T i i')) 1
              k v c Φ.1}).topologicalClosure = ⊤ ∧
      (∀ (Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1 one_ne_zero T er τ hτ Mop)
          (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
          (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ),
        IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m (fun i => ∑ i',
            Fintype.card (T i i')) 1 k v c Φ.1 →
        ∀ (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
          (D : ∀ i, Set (ComplexCharacterParameter F (P i))),
          (∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i) →
          (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i)) →
          (∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
            E i j lam = (hK i).eisensteinSeries (v i j) lam) →
          ⇑((κs : ℂ) • Ebar Φ) =ᵐ[canonicalMeasure F G] fun y => ∑ i,
            (((∑ i', Fintype.card (T i i') : ℕ) : ℂ))⁻¹ * ∫ x, ∑ j, c i j x *
              E i j (imaginaryParameter F (P i) (er i x : RealCharacterParameter F (P i))) y.out
              ∂(spectralMeasure (m i))) ∧
      ∀ i, LinearMap.range Ebar.toLinearMap =
        parabolicSpectrum (hK i) rho hsmooth hcalc (iU i) (l i) (r i) (hA i) (hT i) := by
  classical
  have hM := relativeSpectralTransform F G hG I P M U A p iU l a r hA hT π hU hiso hπ K hK rho
    hsmooth hcalc hKmax hrho P₀ p₀ hmin hK₀ hP₀ μM hμ n' e' β' hβ' eG κ hκ m er hsplit hchart' T w
    cw hwc hinj hsurj hne τ hτrel hτ Mop' hMop'
  have hrel' : ∀ i i' t (v : RealCharacterParameter F (P i)) h,
      Mop i i' t ((e i).symm v) (J' i h) = J' i' (Mop' i i' t ((e' i).symm v) h) := by
    intro i i' t v h
    calc Mop i i' t ((e i).symm v) (J' i h)
        = J' i' (J i' (Mop i i' t ((e i).symm v) (J' i h))) := (hJJ' i' _).symm
      _ = J' i' (Mop' i i' t ((e' i).symm v) (J i (J' i h))) := by rw [hrel]
      _ = J' i' (Mop' i i' t ((e' i).symm v) h) := by rw [hJ'J]
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hκ
  have hc : ∀ _i : I, (κ : ℝ≥0∞) ≠ ∞ := fun _ => ENNReal.coe_ne_top
  have hc' : ∀ _i : I, ((κ : ℝ≥0∞))⁻¹ ≠ ∞ := fun _ => ENNReal.inv_ne_top.2 hκ0
  have key1 : ∀ X : ℝ≥0∞, X * (κ : ℝ≥0∞) = (κ : ℝ≥0∞) * (X * ((1 : ℝ≥0) : ℝ≥0∞)) := fun X => by
    rw [ENNReal.coe_one, mul_one, mul_comm]
  have key2 : ∀ X : ℝ≥0∞, X * ((1 : ℝ≥0) : ℝ≥0∞) = ((κ : ℝ≥0∞))⁻¹ * (X * (κ : ℝ≥0∞)) :=
    fun X => by
      rw [ENNReal.coe_one, mul_one, mul_comm X, ← mul_assoc,
        ENNReal.inv_mul_cancel hκ0 ENNReal.coe_ne_top, one_mul]
  have hν : ∀ i, ((((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) •
      spectralMeasure (m i) = (κ : ℝ≥0∞) • (((((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ *
        ((1 : ℝ≥0) : ℝ≥0∞)) • spectralMeasure (m i)) := fun i => by
    rw [smul_smul, ← key1]
  have hν' : ∀ i, ((((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞)) •
      spectralMeasure (m i) = ((κ : ℝ≥0∞))⁻¹ • (((((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ *
        (κ : ℝ≥0∞)) • spectralMeasure (m i)) := fun i => by
    rw [smul_smul, ← key2]
  have hDS : ∀ x ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1 one_ne_zero T er τ hτ Mop,
      relativeFamilyTransport (nP := (fun i => ∑ i', Fintype.card (T i i'))) (κ := 1) (κ' := κ) J hc
          hν x ∈
        relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n' e' β' m (fun i => ∑ i',
            Fintype.card (T i i')) κ hκ T er τ hτ
          Mop' := fun x hx =>
    relativeFamilyTransport_mem_relativeSymmetricFamilySpace one_ne_zero hκ T er τ hτ Mop Mop' J
      hrel hc hν x hx
  have hDinvS : ∀ x ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n' e' β' m (fun i =>
      ∑ i', Fintype.card (T i i')) κ
      hκ T er τ hτ Mop',
      relativeFamilyTransport (nP := (fun i => ∑ i', Fintype.card (T i i'))) (κ := κ) (κ' := 1) J'
          hc' hν' x ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1 one_ne_zero T er τ hτ Mop := fun x hx =>
    relativeFamilyTransport_mem_relativeSymmetricFamilySpace hκ one_ne_zero T er τ hτ Mop' Mop J'
      hrel' hc' hν' x hx
  have hDD : ∀ x : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1, relativeFamilyTransport (nP := (fun i => ∑ i',
          Fintype.card (T i i'))) (κ := κ) (κ' := 1) J' hc' hν'
      (relativeFamilyTransport (nP := (fun i => ∑ i', Fintype.card (T i i'))) (κ := 1) (κ' := κ) J
          hc hν x) = x :=
    relativeFamilyTransport_leftInverse J J' hJJ' hc hν hc' hν'
  have hDD' : ∀ x : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n' e' β' m
      (fun i => ∑ i', Fintype.card (T i i')) κ, relativeFamilyTransport (nP := (fun i => ∑ i',
          Fintype.card (T i i'))) (κ := 1) (κ' := κ) J hc hν
      (relativeFamilyTransport (nP := (fun i => ∑ i', Fintype.card (T i i'))) (κ := κ) (κ' := 1) J'
          hc' hν' x) = x :=
    relativeFamilyTransport_leftInverse J' J hJ'J hc' hν' hc hν
  have hsm : ∀ x {k : I → ℕ} {v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ}
      {c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ},
      IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m (fun i => ∑ i',
          Fintype.card (T i i')) 1 k v c x →
      IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n' e' β' m (fun i => ∑ i',
          Fintype.card (T i i')) κ k v c
        (relativeFamilyTransport (nP := (fun i => ∑ i', Fintype.card (T i i'))) (κ := 1) (κ' := κ) J
            hc hν x) :=
    fun x _ _ _ hx => relativeFamilyTransport_isRelativeSmoothCompactFamily J hJid hle hc hν x hx
  have hSm : ∀ x, (∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n' e' β' m
      (fun i => ∑ i', Fintype.card (T i i')) κ k v c x) → ∃ k v c, IsRelativeSmoothCompactFamily hK
          rho hsmooth hcalc iU l μM n e β
        m (fun i => ∑ i', Fintype.card (T i i')) 1 k v c (relativeFamilyTransport (nP := (fun i => ∑
            i', Fintype.card (T i i'))) (κ := κ) (κ' := 1) J' hc' hν' x) :=
    fun x hx => hx.elim fun k h => h.elim fun v h => h.elim fun c h =>
      ⟨k, v, c, relativeFamilyTransport_isRelativeSmoothCompactFamily J' hJ'id hle' hc' hν' x h⟩
  have hq : ∀ i, 0 < (Fintype.card (T i i) : ℝ) / ((∑ i', Fintype.card (T i i') : ℕ) : ℝ) :=
    fun i => by
      have hle : Fintype.card (T i i) ≤ ∑ i', Fintype.card (T i i') :=
        Finset.single_le_sum (f := fun i' => Fintype.card (T i i')) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h0 : 0 < Fintype.card (T i i) := Fintype.card_pos_iff.2 (hne i i)
      exact div_pos (by exact_mod_cast h0) (by exact_mod_cast h0.trans_le hle)
  have ht : ∀ i, 0 < (κ : ℝ≥0∞).toReal * s i := fun i =>
    mul_pos (ENNReal.toReal_pos hκ0 ENNReal.coe_ne_top) (hs i)
  refine (exists_pos_sum_eq_mul _ _ hq ht).elim fun σ hσ => ?_
  have hgram : ∀ x y, x ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1 one_ne_zero T er τ hτ Mop → y ∈
          relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) 1 one_ne_zero T er τ hτ Mop →
      (∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m (fun i => ∑ i',
          Fintype.card (T i i')) 1 k v c x) →
      (∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m (fun i => ∑ i',
          Fintype.card (T i i')) 1 k v c y) →
      ⟪x, y⟫_ℂ = (σ : ℂ) * ⟪relativeFamilyTransport (nP := (fun i => ∑ i', Fintype.card (T i i')))
          (κ := 1) (κ' := κ) J hc hν x,
        relativeFamilyTransport (nP := (fun i => ∑ i', Fintype.card (T i i'))) (κ := 1) (κ' := κ) J
            hc hν y⟫_ℂ := by
    intro x y hx hy hSx hSy
    refine hSx.elim fun k₁ h => h.elim fun v₁ h => h.elim fun c₁ hx' => ?_
    refine hSy.elim fun k₂ h => h.elim fun v₂ h => h.elim fun c₂ hy' => ?_
    exact (PiLp.inner_apply x y).trans (hσ.2 _ _ _ (PiLp.inner_apply _ _)
      (fun i => inner_relativeFamilyTransport J hJ hc hν x y i)
      (fun i => inner_apply_eq_card_div_mul_inner hA hT hG hU hiso hπ hK rho hsmooth hcalc hKmax
        hrho hμ hβ' hκ hsplit hchart' hwc hinj hsurj hτrel hτ Mop' hMop' _ _ (hDS x hx)
        (hDS y hy) (hsm x hx') (hsm y hy') hne i))
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ.1
  have hκpos : 0 < (κ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have key3 : ∀ (b : I → ℂ) (z : I → ℂ), (((Real.sqrt σ * (κ : ℝ))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt σ : ℝ) : ℂ) * ∑ i, b i * ((κ : ℝ≥0∞).toReal • z i) = ∑ i, b i * z i := by
    intro b z
    rw [ENNReal.coe_toReal]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((Real.sqrt σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsq.ne'
    have h2 : ((κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκpos.ne'
    field_simp
  refine hM.elim fun Ebar' hE' => ?_
  refine (exists_linearIsometry_comp_transport Ebar'
    (fun x => ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m (fun i =>
        ∑ i', Fintype.card (T i i')) 1
      k v c x)
    (fun x => ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n' e' β' m (fun i
        => ∑ i', Fintype.card (T i i')) κ
      k v c x) hE'.1 _ _ hDS hDinvS hDD hDD' hSm hσ.1 hgram).elim fun Ebar hEbar => ?_
  refine ⟨(Real.sqrt σ * (κ : ℝ))⁻¹, inv_pos.2 (mul_pos hsq hκpos), Ebar, hEbar.1, ?_,
    fun i => hEbar.2.2.trans (hE'.2.2 i)⟩
  intro Φ k v c hΦ E D hD hE hreg
  have h1 := hE'.2.1 ⟨_, hDS Φ.1 Φ.2⟩ k v c (hsm Φ.1 hΦ) E D hD hE hreg
  have h3 : (((Real.sqrt σ * (κ : ℝ))⁻¹ : ℝ) : ℂ) • Ebar Φ =
      ((((Real.sqrt σ * (κ : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.sqrt σ : ℝ) : ℂ)) •
        Ebar' ⟨_, hDS Φ.1 Φ.2⟩ :=
    (congrArg (fun z => (((Real.sqrt σ * (κ : ℝ))⁻¹ : ℝ) : ℂ) • z) (hEbar.2.1 Φ)).trans
      (smul_smul _ _ _)
  refine (Filter.EventuallyEq.of_eq (congrArg
    (fun z : Lp ℂ 2 (canonicalMeasure F G) => (z : CanonicalQuotient F G → ℂ)) h3)).trans
    ((Lp.coeFn_smul _ _).trans ?_)
  filter_upwards [h1] with y hy
  rw [Pi.smul_apply, hy, smul_eq_mul]
  simp only [integral_smul_measure]
  exact key3 _ _

end Weyl

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The spectral transform for arbitrary coordinates** (Getz–Hahn (10.22)–(10.24),
Theorem 10.5.1). Let `d_i = dim_ℝ 𝔞_{P i}^*`, the dimension `n i` of the domain of the chart
`e i` (not the Weyl row count `nP i`). For coordinates `e i` with weights `β i`, choose scalars
`a_i > 0` such that `(y, z) ↦ a_i⁻¹ (e i)⁻¹(er i y + p_i^*(eG z))` preserves Lebesgue measure,
where `p_i^* = realCharacterParameterPullback (p i)` and `eG` is the chart
`ambientParameterChart` with its density `κ` (`exists_isSplitCentreChart`). The coordinates
`x ↦ e i (a_i x)` with weights `x ↦ a_i^{-d_i} β i (a_i⁻¹ x)` and the transported operators
`M(w, λ)` then satisfy the hypotheses of `RelativeSpectralTransformStatement`, and
`relativeSpectralTransformScale_of_transport` transfers its conclusion back along the identity on
functions, which rescales the `L²` inner products of the induced spaces by `a_i^{-d_i}`. -/
theorem relativeSpectralTransformScale : RelativeSpectralTransformScaleStatement := by
  intro F _ _ G _ _ _ hG I _ P M U A _ _ _ _ p _ iU l _ a r _ _ _ hA hT π
  have : ∀ i, LocallyOfFiniteType (P i).X.hom := fun i =>
    IsClosedSubgroup.locallyOfFiniteType (j := p i)
      (inferInstance : IsClosedImmersion (p i).hom.hom.left)
  intro hU hiso hπ K hK N d rho hsmooth hcalc hKmax hrho P₀ _ p₀ _ hmin hK₀ hP₀ μM _ hμ n e β hβ
    m er T _ w cw hwc hinj hsurj hne τ hτrel hτ nP Mop hMop
  classical
  let eG := ambientParameterChart (F := F) (G := G) hG
  refine (exists_isSplitCentreChart hG eG).elim fun κ0 hκ0 => ?_
  let Θ : ∀ i, ((Fin (m i) → ℝ) × (Fin (Module.finrank ℝ (RealCharacterParameter F G)) → ℝ))
      ≃ₗ[ℝ] (Fin (n i) → ℝ) := fun i =>
    ((er i).prodCongr eG).trans ((relativeAmbientParameterEquiv (r i) hG).trans (e i).symm)
  have hΘ := fun i => exists_measurePreserving_inv_smul (Θ i)
  choose sc hsc hamp using hΘ
  let e' : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i) := fun i =>
    smulChart (e i) (hsc i).ne'
  let β' : ∀ i, (Fin (n i) → ℝ) → ℝ := fun i => scaledWeight (β i) (sc i)
  have hβ' : ∀ i, Continuous (β' i) ∧ HasCompactSupport (β' i) ∧ (∀ y, 0 ≤ β' i y) ∧
      ∫ y, β' i y = 1 := fun i => scaledWeight_spec (hβ i) (hsc i)
  have hchart' : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e' i) := by
    intro i
    have hfun : (fun x : (Fin (m i) → ℝ) × (Fin (Module.finrank ℝ (RealCharacterParameter F G)) → ℝ)
        =>
        (e' i).symm ((er i x.1 : RealCharacterParameter F (P i)) +
          realCharacterParameterPullback (p i) (eG x.2))) = fun x => (sc i)⁻¹ • Θ i x := by
      funext x
      simp only [e', smulChart_symm_apply, Θ, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, relativeAmbientParameterEquiv_apply]
    unfold IsRelativeParameterChart
    rw [hfun]
    exact hamp i
  have hμ' : ∀ i, inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i) =
      ENNReal.ofReal (sc i ^ n i)⁻¹ • inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)
          :=
    fun i => inducedL2Measure_smul K (hK i).isCompact (l i) (μM i) (e i) (β i) (hsc i)
  have hμ'' : ∀ i, inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i) =
      ENNReal.ofReal (sc i ^ n i) • inducedL2Measure K (hK i).isCompact (l i) (μM i) (e' i) (β' i)
          := by
    intro i
    rw [hμ' i, smul_smul, ← ENNReal.ofReal_mul (pow_nonneg (hsc i).le _),
      mul_inv_cancel₀ (pow_ne_zero _ (hsc i).ne'), ENNReal.ofReal_one, one_smul]
  let J : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
      (e i) (β i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e' i) (β' i) := fun i =>
    inducedHilbertRescale K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
      ENNReal.ofReal_ne_top (hμ' i)
  let J' : ∀ i, inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
      (e' i) (β' i) →L[ℂ]
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
        (e i) (β i) := fun i =>
    inducedHilbertRescale K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
      ENNReal.ofReal_ne_top (hμ'' i)
  have hs : ∀ i, 0 < (ENNReal.ofReal (sc i ^ n i)⁻¹).toReal := fun i => by
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (hsc i).le _))]
    exact inv_pos.2 (pow_pos (hsc i) _)
  have hJJ' : ∀ i x, J' i (J i x) = x := fun i x =>
    inducedHilbertRescale_inv K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hμ' i) (hμ'' i) x
  have hJ'J : ∀ i x, J i (J' i x) = x := fun i x =>
    inducedHilbertRescale_inv K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hμ'' i) (hμ' i) x
  let Mop' : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e' i)
          (β' i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e' i') (β' i') := fun i i' t x =>
    (J i').comp ((Mop i i' t (sc i • x)).comp (J' i))
  have hMop' : ∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i)
      (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
      (e' i) (e' i') (β' i) (β' i') (Mop' i i' t) := fun i i' t =>
    IsImaginaryIntertwiningOperator.transport (hMop i i' t) (J' i)
      (fun h => coeFn_inducedHilbertRescale K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
        (l i) (μM i) ENNReal.ofReal_ne_top (hμ'' i) h)
      (ae_le_of_eq_smul (hμ'' i)) (J i')
      (fun h => coeFn_inducedHilbertRescale K (hK i').isCompact rho hsmooth hcalc (p i') (iU i')
        (l i') (μM i') ENNReal.ofReal_ne_top (hμ' i') h)
      (ae_le_of_eq_smul (hμ' i')) (fun x => sc i • x) (fun x => rfl)
  have hrel : ∀ i i' t (v : RealCharacterParameter F (P i)) h,
      Mop' i i' t ((e' i).symm v) (J i h) = J i' (Mop i i' t ((e i).symm v) h) := by
    intro i i' t v h
    show J i' (Mop i i' t (sc i • (smulChart (e i) (hsc i).ne').symm v) (J' i (J i h))) = _
    rw [smulChart_symm_apply, smul_inv_smul₀ (hsc i).ne', hJJ']
  exact relativeSpectralTransformScale_of_transport (e' := e') (β' := β') hA hT hG hU hiso hπ hK
    rho hsmooth hcalc hKmax hrho P₀ p₀ hmin hK₀ hP₀ hμ hβ' hκ0.1 hκ0.2 hchart' hwc hinj hsurj hne
    hτrel hτ Mop Mop' hMop' J J' hs
    (fun i x y => inner_inducedHilbertRescale K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
      (l i) (μM i) ENNReal.ofReal_ne_top (hμ' i) x y)
    hJJ' hJ'J
    (fun i h => coeFn_inducedHilbertRescale K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
      (l i) (μM i) ENNReal.ofReal_ne_top (hμ' i) h)
    (fun i => ae_le_of_eq_smul (hμ' i))
    (fun i h => coeFn_inducedHilbertRescale K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
      (l i) (μM i) ENNReal.ofReal_ne_top (hμ'' i) h)
    (fun i => ae_le_of_eq_smul (hμ'' i)) hrel

end Langlands.Global
