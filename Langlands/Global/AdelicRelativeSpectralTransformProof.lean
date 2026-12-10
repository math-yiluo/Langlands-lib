import Langlands.Global.AdelicRelativeSpectralTransformRange

/-! # The unitary spectral transform on `[G]` -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic RestrictionSplitCentre

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The unitary spectral transform on `[G]`** (Getz–Hahn (10.22)–(10.24), Theorem 10.5.1;
Arthur 2005, Theorem 7.2(b)). The isometry is the extension of the relative transform
`relativeTransformSum` from the dense set of smooth compactly supported Weyl-compatible families
(`exists_linearIsometry_of_wavePackets_submodule`, with the Gram identity
`relativeTransformSum_gram` and the density `relativeSmoothCompactFamily_dense`); its range is
`parabolicSpectrum` by `range_eq_parabolicSpectrum_of_core`. -/
theorem relativeSpectralTransform : RelativeSpectralTransformStatement := by
  intro F _ _ G _ _ _ hG I _ P M U A _ _ _ _ p _ iU l _ a r _ _ _ hA hT π
  have : ∀ i, LocallyOfFiniteType (P i).X.hom := fun i =>
    IsClosedSubgroup.locallyOfFiniteType (j := p i)
      (inferInstance : IsClosedImmersion (p i).hom.hom.left)
  intro hU hiso hπ K hK N d rho hsmooth hcalc hKmax hrho P₀ _ p₀ _ hmin hK₀ hP₀ μM _ hμ n e β hβ
    nG eG κ hκ m er hsplit hchart T _ w cw hwc hinj hsurj hne τ hτrel hτ nP Mop hMop
  classical
  -- `obtain`, `cases` and `subst` are avoided: type checking their motives on goals involving the
  -- family spaces times out. Existentials are opened with `Exists.elim` and `choose`.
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
  have hC := completeSpace_relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
    (fun i => ∑ i', Fintype.card (T i i')) hκ T er τ hτ Mop
  have hd := relativeSmoothCompactFamily_dense hA hT hG hU hiso hπ hK rho hsmooth hcalc hKmax hrho
    hμ hβ hκ hchart hwc hinj hsurj hτrel hτ Mop hMop
  let Rel : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop →
      (CanonicalQuotient F G → ℂ) → Prop := fun Φ f =>
    ∃ (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
      (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ)
      (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
      (D : ∀ i, Set (ComplexCharacterParameter F (P i))),
      IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
        (fun i => ∑ i', Fintype.card (T i i')) κ k v c Φ.1 ∧
      (∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i) ∧
      (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i)) ∧
      (∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
        E i j lam = (hK i).eisensteinSeries (v i j) lam) ∧
      f = fun y => relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i')) κ c E y.out
  have hex : ∀ Φ ∈ {Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop |
        ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
          (fun i => ∑ i', Fintype.card (T i i')) κ k v c Φ.1}, ∃ f, Rel Φ f := by
    intro Φ hΦ
    have h1 := hΦ.choose_spec.choose_spec.choose_spec
    have h2 := hcont _ _ h1.1
    exact ⟨_, hΦ.choose, hΦ.choose_spec.choose, hΦ.choose_spec.choose_spec.choose, h2.choose,
      h2.choose_spec.choose, h1, h2.choose_spec.choose_spec.1, h2.choose_spec.choose_spec.2.1,
      h2.choose_spec.choose_spec.2.2, rfl⟩
  have hgram : ∀ Φ f Φ' f', Rel Φ f → Rel Φ' f' → MemLp f 2 (canonicalMeasure F G) ∧
      ∫ x, (starRingEnd ℂ) (f x) * f' x ∂(canonicalMeasure F G) =
        inner ℂ (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m
          (fun i => ∑ i', Fintype.card (T i i')) κ) Φ' := by
    intro Φ f Φ' f' h h'
    refine h.elim fun k₁ h => h.elim fun v₁ h => h.elim fun c₁ h => h.elim fun E₁ h =>
      h.elim fun D₁ h => ?_
    refine h'.elim fun k₂ h' => h'.elim fun v₂ h' => h'.elim fun c₂ h' => h'.elim fun E₂ h' =>
      h'.elim fun D₂ h' => ?_
    have hg := relativeTransformSum_gram hA hT hG hU hiso hπ hK rho hsmooth hcalc hKmax hrho hμ
      hβ hκ hsplit hchart hwc hinj hsurj hτrel hτ Mop hMop Φ.1 Φ'.1 Φ.2 Φ'.2 h.1 E₁ D₁ h.2.1
      h.2.2.1 h.2.2.2.1 h'.1 E₂ D₂ h'.2.1 h'.2.2.1 h'.2.2.2.1
    have hf := h.2.2.2.2
    have hf' := h'.2.2.2.2
    refine ⟨by rw [hf]; exact hg.1, ?_⟩
    exact (congrArg₂ (fun g g' : CanonicalQuotient F G → ℂ =>
      ∫ x, (starRingEnd ℂ) (g x) * g' x ∂(canonicalMeasure F G)) hf hf').trans hg.2
  have hred := exists_linearIsometry_of_wavePackets_submodule
    (relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop) _ hd Rel hex hgram
    (fun (y : Empty) => y.elim) (fun y => y.elim) (fun _ _ _ y => y.elim)
  have hW : ∀ i i', ∃ (w' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c' : M i' ⟶ M i),
      IsWeylConjugation (p i) (l i) (p i') (l i') w' c' :=
    fun i i' => ⟨w i i' (hne i i').some, cw i i' (hne i i').some, hwc i i' _⟩
  have hcore : ∀ i (v : AdelicGroupPoints F G → ℂ) (c : (Fin (m i) → ℝ) → ℂ)
      (E : ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (P i))),
      IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) v →
      ContDiff ℝ (⊤ : ℕ∞) c → HasCompactSupport c →
      Set.range (imaginaryParameter F (P i)) ⊆ D →
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
        E lam = (hK i).eisensteinSeries v lam) →
      ∃ x, ⇑(hred.choose x) =ᵐ[canonicalMeasure F G] fun y =>
        ∫ z, c z * E (imaginaryParameter F (P i) (er i z : RealCharacterParameter F (P i))) y.out
          ∂spectralMeasure (m i) := by
    intro i v c E D hv hc hcc hD hE hreg
    have hB := exists_relativeSymmetrizedWavePacket hA hT hG hU hiso hπ hK rho hsmooth hcalc
      hKmax hrho hμ hβ hκ hwc hinj hsurj hτrel hτ Mop hMop i hv hc hcc E D hD hE hreg
    refine hB.elim fun Φ hB => ?_
    refine hB.2.elim fun k hB2 => hB2.elim fun v' hB2 => hB2.elim fun c' hB2 => ?_
    refine hB2.2.elim fun E' hB3 => hB3.elim fun D' hB3 => ?_
    exact ⟨⟨Φ, hB.1⟩, (hred.choose_spec.1 ⟨Φ, hB.1⟩ _
      ⟨k, v', c', E', D', hB2.1, hB3.1, hB3.2.1, hB3.2.2.1, rfl⟩).trans
        (Filter.Eventually.of_forall fun y => hB3.2.2.2 y.out)⟩
  have hsm : ∀ x ∈ {Φ : relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop |
        ∃ k v c, IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
          (fun i => ∑ i', Fintype.card (T i i')) κ k v c Φ.1},
      ∃ (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
        (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ)
        (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
        (D : ∀ i, Set (ComplexCharacterParameter F (P i))),
        (∀ i j, IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
          (l i) (v i j)) ∧
        (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (c i j) ∧ HasCompactSupport (c i j)) ∧
        (∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i) ∧
        (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i)) ∧
        (∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
          E i j lam = (hK i).eisensteinSeries (v i j) lam) ∧
        ⇑(hred.choose x) =ᵐ[canonicalMeasure F G] fun y => ∑ i, ∑ j,
          ∫ z, c i j z *
            E i j (imaginaryParameter F (P i) (er i z : RealCharacterParameter F (P i))) y.out
            ∂spectralMeasure (m i) := by
    intro x hx
    have h1 := hx.choose_spec.choose_spec.choose_spec
    have h2 := hcont _ _ h1.1
    refine h2.elim fun E h2 => h2.elim fun D h2 => ?_
    refine ⟨hx.choose, hx.choose_spec.choose, fun i j z =>
      ((∑ i', Fintype.card (T i i') : ℕ) : ℂ)⁻¹ * (κ : ℂ) * hx.choose_spec.choose_spec.choose i j z,
      E, D, h1.1, fun i j => ⟨contDiff_const.mul (h1.2.1 i j).1, (h1.2.1 i j).2.mul_left⟩, h2.1,
      h2.2.1, h2.2.2, ?_⟩
    exact (hred.choose_spec.1 x _ ⟨hx.choose, hx.choose_spec.choose,
      hx.choose_spec.choose_spec.choose, E, D, h1, h2.1, h2.2.1, h2.2.2, rfl⟩).trans
        (Filter.Eventually.of_forall fun y =>
          relativeTransformSum_eq_sum e h1.2.1 h2.1 h2.2.1 y.out)
  refine ⟨hred.choose, hd, ?_, fun i₀ => ?_⟩
  · intro Φ k v c hΦ E D hD hE hreg
    exact hred.choose_spec.1 Φ _ ⟨k, v, c, E, D, hΦ, hD, hE, hreg, rfl⟩
  · exact range_eq_parabolicSpectrum_of_core hA hT hG hU hK rho hsmooth hcalc hKmax hrho P₀ p₀
      hmin hK₀ hP₀ hW e hred.choose hred.choose_spec.2.1 _ hd hcore hsm i₀

end Langlands.Global
