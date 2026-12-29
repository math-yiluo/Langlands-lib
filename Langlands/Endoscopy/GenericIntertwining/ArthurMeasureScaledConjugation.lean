import Langlands.Endoscopy.GenericIntertwining.ArthurMeasureConjugation
import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling

/-! # Arthur's measures under conjugation that rescales the root vectors

Let `G` be a topological group of invertible `D × D` matrices over `L`, `X` a finite family of matrices and
`g ∈ G` an element whose matrix `W` permutes the family up to scalars,
`W X_q W⁻¹ = ε_q X_{σ q}` with `σ` a permutation and `ε_q ∈ F` nonzero. Let multiplication by
`ε_q` push the σ-finite measure `μF` on `F` forward to `k_q • μF`, and let conjugation by `g`
carry `Q, Q'` to `R, R'` (`Lift.Transports`). Assume `[MeasurableMul F]` and almost
everywhere measurability of the coset map for `Q, Q'`. If the factors satisfy the product identity
`∏_q c_q k_q = ∏_q c_{σ q}` over the roots `q` of `N_{Q'}` that are not roots of `N_Q`, then
conjugation by `g` carries `arthurMeasure μF X c Q Q'` to `arthurMeasure μF X c R R'`
(`arthurMeasure_lintegral_conj_of_prod`).

This generalizes `arthurMeasure_lintegral_conj`, where every `k_q = 1` and `c_{σ q} = c_q`
root by root. For quasi-split even orthogonal groups with nonsquare discriminant,
the ratios `c_q k_q / c_{σ q}` on a binary-plane pair can be `|d|^{-1/2}` and `|d|^{1/2}`.
Their product is `1` even when neither ratio is `1`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport

universe u v w

open ArthurMeasure

/-- **Arthur's measures under conjugation, product form.** Let `x : Lift P P'` carry `Q, Q'`
onto `R, R'`, and let the matrix `W` of `x̃ = x.rep` permute the root vectors up to scalars,
`W X_q W⁻¹ = ε_q X_{σ q}` with `ε_q ≠ 0`, where multiplication by `ε_q` scales `μF` by `k_q`.
If `∏_q c_q k_q = ∏_q c_{σ q}`, the products over the roots `q` of `N_{Q'}` that are not roots
of `N_Q`, and the coset map of `Q, Q'` is almost everywhere measurable, then for functions `Φ`
on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `Φ'` on `(N_R ∩ N_{R'}) \ N_{R'}` with
`Φ (y) = Φ' (x̃ y x̃⁻¹)`, the integrals of `Φ` for `arthurMeasure μF X c Q Q'` and of `Φ'` for
`arthurMeasure μF X c R R'` agree. -/
theorem arthurMeasure_lintegral_conj_of_prod {L : Type v} [Field L] {D : ℕ} {F : Type w}
    [Field F] [Algebra F L] [MeasurableSpace F] [MeasurableMul F] (μF : Measure F)
    [SigmaFinite μF] {ι : Type u} [Fintype ι] (X : ι → Matrix (Fin D) (Fin D) L)
    (c : ι → ℝ≥0∞) {G : Subgroup (GeneralLinear D L)} [TopologicalSpace G]
    [IsTopologicalGroup G] {P P' : Parabolic G} (x : Lift P P') (σ : ι ≃ ι) (ε : ι → F)
    (hε0 : ∀ q, ε q ≠ 0) (k : ι → ℝ≥0) (hk : ∀ q, μF.map (fun t => ε q * t) = k q • μF)
    (hX : ∀ q, ((x.rep : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) * X q *
      (((x.rep : GeneralLinear D L)⁻¹ : GeneralLinear D L) : Matrix (Fin D) (Fin D) L) =
        ε q • X (σ q))
    {Q Q' : LeviParabolic P.M} {R R' : LeviParabolic P'.M}
    (h : x.Transports Q R) (h' : x.Transports Q' R')
    (hc : ∏ q ∈ movingRoots F X Q.N Q'.N, c q * k q =
      ∏ q ∈ movingRoots F X Q.N Q'.N, c (σ q))
    (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient R.N R'.N 1 → ℝ≥0∞)
    (hf : @AEMeasurable _ _ (borel _) _ (fun t : movingRoots F X Q.N Q'.N → F =>
      cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))) (Measure.pi fun _ => μF))
    (hΦ : ∀ (y : Q'.N) (y' : R'.N), (y' : G) = x.rep * y * x.rep⁻¹ →
      Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) :
    ∫⁻ z, Φ z ∂(arthurMeasure μF X c Q Q') = ∫⁻ z, Φ' z ∂(arthurMeasure μF X c R R') := by
  classical
  let : MeasurableSpace (WeylQuotient Q.N Q'.N 1) := borel _
  have : BorelSpace (WeylQuotient Q.N Q'.N 1) := ⟨rfl⟩
  let : MeasurableSpace (WeylQuotient R.N R'.N 1) := borel _
  have : BorelSpace (WeylQuotient R.N R'.N 1) := ⟨rfl⟩
  let e : Q'.N ≃ₜ* R'.N := subgroupEquiv (Continuous.innerConjugationEquiv x.rep) h'.radical
  have he : ∀ y : Q'.N, ((e y : R'.N) : G) = x.rep * (y : G) * x.rep⁻¹ := fun _ => rfl
  have hΓ : (movedRadical Q.N 1).subgroupOf Q'.N =
      ((movedRadical R.N 1).subgroupOf R'.N).comap e.toMonoidHom := by
    ext y
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change (MulAut.conj (1 : G)⁻¹).toMonoidHom (y : G) ∈ Q.N ↔
      (MulAut.conj (1 : G)⁻¹).toMonoidHom ((e y : R'.N) : G) ∈ R.N
    simp only [inv_one, map_one, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulAut.one_apply]
    rw [he, h.radical]
  let T : WeylQuotient Q.N Q'.N 1 ≃ₜ WeylQuotient R.N R'.N 1 :=
    QuotientIntegration.leftQuotientHomeomorphOfOpenHom e.toMonoidHom _ _ hΓ
      e.continuous e.isOpenMap (fun y => ⟨e.symm y, by
        change y * (e (e.symm y))⁻¹ ∈ _
        rw [ContinuousMulEquiv.apply_symm_apply, mul_inv_cancel]
        exact Subgroup.one_mem _⟩)
  have hT : ∀ (y : Q'.N) (y₁ : R'.N), (y₁ : G) = x.rep * y * x.rep⁻¹ →
      T (Quotient.mk _ y) = Quotient.mk _ y₁ := by
    intro y y₁ hy
    have hey : e y = y₁ := Subtype.ext ((he y).trans hy.symm)
    rw [← hey]
    rfl
  have hmem : ∀ q, q ∈ movingRoots F X Q.N Q'.N ↔ σ q ∈ movingRoots F X R.N R'.N :=
    mem_movingRoots_conj X x.rep σ ε hε0 hX h.radical h'.radical
  let eM : movingRoots F X Q.N Q'.N ≃ movingRoots F X R.N R'.N := σ.subtypeEquiv hmem
  let π₁ : (movingRoots F X Q.N Q'.N → F) ≃ᵐ (movingRoots F X Q.N Q'.N → F) :=
    MeasurableEquiv.piCongrRight fun q : movingRoots F X Q.N Q'.N =>
      MeasurableEquiv.mulLeft₀ (ε q) (hε0 q)
  let π₂ : (movingRoots F X Q.N Q'.N → F) ≃ᵐ (movingRoots F X R.N R'.N → F) :=
    MeasurableEquiv.piCongrLeft (fun _ => F) eM
  let π : (movingRoots F X Q.N Q'.N → F) ≃ᵐ (movingRoots F X R.N R'.N → F) := π₁.trans π₂
  have hπt : ∀ (t : movingRoots F X Q.N Q'.N → F) (q : movingRoots F X Q.N Q'.N),
      π t (eM q) = ε q * t q := by
    intro t q
    simp only [π, π₁, π₂, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrRight]
    rfl
  -- the image of the product measure under `π` is the product measure scaled by `∏ k_q`
  have hσk : ∀ q : movingRoots F X Q.N Q'.N, SigmaFinite (μF.map fun t => ε q * t) := by
    intro q
    rw [hk]
    infer_instance
  have hπ₁ : (Measure.pi fun _ : movingRoots F X Q.N Q'.N => μF).map π₁ =
      (∏ q : movingRoots F X Q.N Q'.N, k q) • Measure.pi fun _ => μF := by
    have h1 : (Measure.pi fun _ : movingRoots F X Q.N Q'.N => μF).map π₁ =
        Measure.pi fun q : movingRoots F X Q.N Q'.N => μF.map fun t => ε q * t :=
      Measure.pi_map_pi (f := fun (q : movingRoots F X Q.N Q'.N) (t : F) => ε q * t)
        fun q => (measurable_const_mul (ε q)).aemeasurable
    rw [h1, ← Langlands.HarmonicAnalysis.pi_nnreal_smul]
    congr 1
    funext q
    exact hk q
  have hπmap : (Measure.pi fun _ : movingRoots F X Q.N Q'.N => μF).map π =
      (∏ q : movingRoots F X Q.N Q'.N, k q) • Measure.pi fun _ => μF := by
    rw [show (π : (movingRoots F X Q.N Q'.N → F) → _) = π₂ ∘ π₁ from rfl,
      ← Measure.map_map π₂.measurable π₁.measurable, hπ₁,
      Measure.map_smul _ π₂.measurable.aemeasurable]
    congr 1
    exact Measure.pi_map_piCongrLeft eM (fun _ => μF)
  have hfun : (T ∘ fun t : movingRoots F X Q.N Q'.N → F =>
        cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))) =
      (fun t : movingRoots F X R.N R'.N → F =>
        cosetOf (N := R.N) (N' := R'.N) (expMat (∑ r, t r • X r))) ∘ π := by
    funext t
    simp only [Function.comp_apply]
    rw [cosetOf_conj x.rep h'.radical T hT, ← expMat_conj]
    congr 2
    rw [Finset.mul_sum, Finset.sum_mul, ← eM.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_smul, hπt, mul_comm]
    rfl
  -- the coset map of `R, R'` is almost everywhere measurable for the scaled product measure
  have hfR : AEMeasurable (fun t : movingRoots F X R.N R'.N → F =>
      cosetOf (N := R.N) (N' := R'.N) (expMat (∑ r, t r • X r)))
      ((∏ q : movingRoots F X Q.N Q'.N, k q) • Measure.pi fun _ => μF) := by
    rw [← hπmap, π.measurableEmbedding.aemeasurable_map_iff, ← hfun]
    exact T.toMeasurableEquiv.measurable.comp_aemeasurable hf
  have hprod : (∏ q ∈ movingRoots F X Q.N Q'.N, c q) *
      ((∏ q : movingRoots F X Q.N Q'.N, k q : ℝ≥0) : ℝ≥0∞) =
      ∏ r ∈ movingRoots F X R.N R'.N, c r := by
    rw [ENNReal.ofNNReal_finsetProd, Finset.prod_coe_sort (movingRoots F X Q.N Q'.N)
      (fun q => ((k q : ℝ≥0) : ℝ≥0∞)), ← Finset.prod_mul_distrib, hc,
      ← Finset.prod_coe_sort (movingRoots F X Q.N Q'.N),
      ← Finset.prod_coe_sort (movingRoots F X R.N R'.N), ← eM.prod_comp]
    rfl
  have hmap : (arthurMeasure μF X c Q Q').map T.toMeasurableEquiv =
      arthurMeasure μF X c R R' := by
    unfold arthurMeasure
    rw [Measure.map_smul _ T.toMeasurableEquiv.measurable.aemeasurable]
    have hT' : AEMeasurable T.toMeasurableEquiv ((Measure.pi fun _ => μF).map
        fun t : movingRoots F X Q.N Q'.N → F =>
          cosetOf (N := Q.N) (N' := Q'.N) (expMat (∑ q, t q • X q))) :=
      T.toMeasurableEquiv.measurable.aemeasurable
    rw [hT'.map_map_of_aemeasurable hf]
    change (∏ q ∈ movingRoots F X Q.N Q'.N, c q) • Measure.map (T ∘ _) _ = _
    rw [hfun, map_comp_measurableEquiv π, hπmap]
    rw [ENNReal.smul_def] at hfR ⊢
    rcases eq_or_ne ((∏ q : movingRoots F X Q.N Q'.N, k q : ℝ≥0) : ℝ≥0∞) 0 with h0 | h0
    · rw [h0, zero_smul, Measure.map_zero, smul_zero, ← hprod, h0, mul_zero, zero_smul]
    · rw [Measure.map_smul _ ((aemeasurable_smul_measure_iff h0).mp hfR), smul_smul, hprod]
  rw [← hmap, lintegral_map_equiv]
  congr 1
  funext z
  induction z using Quotient.inductionOn with
  | h y => exact hΦ y (e y) rfl

end Langlands.Endoscopy.GenericIntertwining
