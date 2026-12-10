import Langlands.Global.AdelicRelativeSpectralTransformDensity
import Langlands.Global.AdelicRelativeWavePacketAssociationProof
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicIntertwiningRepresentativeProof
import Langlands.Global.AdelicInducedRestrictionMemLp
import Langlands.Global.AdelicEisensteinFunctionalEquationProof
import Langlands.Global.AdelicEisensteinTruncationImaginaryInputs
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof

/-! # The range of the relative spectral transform -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

section WeylCoordinates

variable {F : Type} [Field F] [NumberField F]
  {G P M Q M' : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left]
  {l : M ⟶ P} {l' : M' ⟶ Q} {a : A.toGrp ⟶ M} {a' : A'.toGrp ⟶ M'}

/-- The coordinate form `τ` of `λ ↦ wλ` on the relative parameters is a linear isomorphism. -/
theorem exists_relativeWeylCoordinate_linearEquiv (r : ParabolicRootPresentation p l a)
    (r' : ParabolicRootPresentation q l' a') {π' : Q ⟶ M'} (hπ' : l' ≫ π' = 𝟙 M')
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hw : IsWeylConjugation p l q l' w c) {m m' : ℕ}
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (er' : (Fin m' → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) q)
    (τ : (Fin m → ℝ) → (Fin m' → ℝ))
    (hτ : ∀ y, (er' (τ y) : RealCharacterParameter F Q) = realWeylParameter l c π' (er y)) :
    ∃ L : (Fin m → ℝ) ≃L[ℝ] (Fin m' → ℝ), ∀ y, L y = τ y := by
  obtain ⟨eW, heW⟩ := exists_relativeWeylParameter_linearEquiv r r' hπ' hw
  refine ⟨((er.trans eW).trans er'.symm).toContinuousLinearEquiv, fun y => ?_⟩
  apply er'.injective
  apply Subtype.ext
  change (er' (er'.symm (eW (er y))) : RealCharacterParameter F Q) = _
  rw [LinearEquiv.apply_symm_apply, heW, hτ]

omit [IsAffineHom G.X.hom] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- A scalar function meromorphic in coordinates whose domain of holomorphy `D` contains the
imaginary axis (so it is holomorphic on `D`) is smooth along the imaginary relative
parameters, read in coordinates `er`. -/
theorem contDiff_comp_imaginaryParameter_relative {n m : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    {coeff : ComplexCharacterParameter F P → ℂ} {D : Set (ComplexCharacterParameter F P)}
    (hc : IsMeromorphicInCoordinatesOn coeff D) (hD : Set.range (imaginaryParameter F P) ⊆ D) :
    ContDiff ℝ (⊤ : ℕ∞) fun x =>
      coeff (imaginaryParameter F P (er x : RealCharacterParameter F P)) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    e.symm.toLinearMap ∘ₗ (relativeParameterSpace (F := F) p).subtype ∘ₗ er.toLinearMap
  have h := (contDiff_comp_imaginaryParameter e hc hD).comp
    (LinearMap.toContinuousLinearMap L).contDiff
  convert h using 2 with x
  simp [L]

end WeylCoordinates

/-- `spectralMeasure n` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_spectralMeasure (n : ℕ) :
    IsFiniteMeasureOnCompacts (spectralMeasure n) := by
  unfold spectralMeasure
  refine IsFiniteMeasureOnCompacts.smul _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ?_))
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- A continuous compactly supported function is integrable for `spectralMeasure n`. -/
theorem integrable_spectralMeasure_of_continuous {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {b : (Fin n → ℝ) → H} (hb : Continuous b) (hbc : HasCompactSupport b) :
    Integrable b (spectralMeasure n) := by
  have := isFiniteMeasureOnCompacts_spectralMeasure n
  exact hb.integrable_of_hasCompactSupport hbc

/-- A linear change of coordinates multiplies integrals for `spectralMeasure` by a constant:
`∫ F = |det L| ∫ F ∘ L`. -/
theorem exists_integral_comp_linearEquiv {m : ℕ} (L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
    ∃ a : ℝ, ∀ f : (Fin m → ℝ) → ℂ,
      ∫ x, f x ∂spectralMeasure m = (a : ℂ) * ∫ y, f (L y) ∂spectralMeasure m := by
  let Le := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' L).ne_zero
  have hmap : Measure.map Le (spectralMeasure m) =
      ENNReal.ofReal |(LinearMap.det (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))⁻¹| •
        spectralMeasure m := by
    unfold spectralMeasure
    rw [Measure.map_smul _ Le.measurable.aemeasurable]
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
    change Measure.map (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) volume = _ at h
    change _ • Measure.map (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) volume = _
    rw [h, smul_comm]
  refine ⟨|LinearMap.det (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))|, fun f => ?_⟩
  have h1 : ∫ y, f y ∂Measure.map Le (spectralMeasure m) = ∫ x, f (Le x) ∂spectralMeasure m :=
    integral_map_equiv Le f
  rw [hmap, integral_smul_measure] at h1
  change _ = _ * ∫ y, f (Le y) ∂spectralMeasure m
  rw [← h1, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.2 hdet), Complex.ofReal_one, one_mul]

/-- The classes of finitely many functions summed: `⇑(∑ f_j) = ∑ Θ_j` almost everywhere when
`⇑f_j = Θ_j` almost everywhere. -/
theorem coeFn_sum_ae {α J : Type*} [MeasurableSpace α] {μ' : Measure α} [Fintype J]
    (f : J → Lp ℂ 2 μ') {Θ : J → α → ℂ} (h : ∀ j, ⇑(f j) =ᵐ[μ'] Θ j) :
    ⇑(∑ j, f j) =ᵐ[μ'] fun y => ∑ j, Θ j y := by
  have hall : ∀ᵐ y ∂μ', ∀ j, f j y = Θ j y := ae_all_iff.2 h
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f, hall] with y hy1 hy2
  rw [hy1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hy2 j

section SingleParabolic

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}

omit [IsAffine U.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- A single-generator wave packet in coordinates `er` is a wave packet. -/
theorem isRelativeWavePacket_single (hK : IsIwasawaCompact p K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : U ⟶ P) (l : M ⟶ P)
    {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp) {m : ℕ}
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p) {v : AdelicGroupPoints F G → ℂ}
    (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l v)
    {c : (Fin m → ℝ) → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcc : HasCompactSupport c)
    {E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ}
    {D : Set (ComplexCharacterParameter F P)} (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hreg : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam) :
    IsRelativeWavePacket hK rho hsmooth hcalc iU l r hA hT
      (fun g => ∫ x, c x * E (imaginaryParameter F P (er x : RealCharacterParameter F P)) g
        ∂spectralMeasure m) :=
  ⟨m, er, 1, fun _ => v, fun _ => c, fun _ => E, D, fun _ => hv, fun _ => ⟨hc, hcc⟩, hD,
    fun _ => hE, fun _ => hreg, by simp⟩

omit [IsAffine U.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- A wave packet of `P`, in arbitrary coordinates of `(𝔞_M^G)^*`, is a finite sum of
single-generator wave packets in the coordinates `er`: by a linear change of variables. -/
theorem exists_wavePacket_coordinates (hK : IsIwasawaCompact p K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : U ⟶ P) (l : M ⟶ P)
    {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp) {n m : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p) {Θ : AdelicGroupPoints F G → ℂ}
    (hΘ : IsRelativeWavePacket hK rho hsmooth hcalc iU l r hA hT Θ) :
    ∃ (k : ℕ) (v : Fin k → AdelicGroupPoints F G → ℂ) (c : Fin k → (Fin m → ℝ) → ℂ)
      (E : Fin k → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F P)),
      (∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l (v j)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (c j) ∧ HasCompactSupport (c j)) ∧
      Set.range (imaginaryParameter F P) ⊆ D ∧
      (∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D) ∧
      (∀ j, ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        E j lam = hK.eisensteinSeries (v j) lam) ∧
      ∀ g, Θ g = ∑ j, ∫ x, c j x *
        E j (imaginaryParameter F P (er x : RealCharacterParameter F P)) g ∂spectralMeasure m := by
  obtain ⟨n', e', k, v, c, E, D, hv, hc, hD, hE, hreg, hΘeq⟩ := hΘ
  have hn : n' = m := by
    have := (e'.trans er.symm).finrank_eq
    simpa using this
  subst n'
  let L := er.trans e'.symm
  obtain ⟨a', ha⟩ := exists_integral_comp_linearEquiv L
  refine ⟨k, v, fun j y => (a' : ℂ) * c j (L y), E, D, hv, fun j =>
    ⟨contDiff_const.mul ((hc j).1.comp L.toContinuousLinearEquiv.contDiff),
      ((hc j).2.comp_homeomorph L.toContinuousLinearEquiv.toHomeomorph).mul_left⟩,
    hD, hE, hreg, fun g => ?_⟩
  have hL (y : Fin m → ℝ) : (e' (L y) : RealCharacterParameter F P) = er y := by
    simp [L]
  have hint (j : Fin k) : Integrable (fun y => (a' : ℂ) * c j (L y) *
      E j (imaginaryParameter F P (er y : RealCharacterParameter F P)) g) (spectralMeasure m) :=
    integrable_spectralMeasure_of_continuous
      ((continuous_const.mul ((hc j).1.continuous.comp L.toContinuousLinearEquiv.continuous)).mul
        (contDiff_comp_imaginaryParameter_relative e er (hE j g) hD).continuous)
      ((hc j).2.comp_homeomorph L.toContinuousLinearEquiv.toHomeomorph).mul_left.mul_right
  rw [hΘeq]
  beta_reduce
  rw [ha, ← integral_finsetSum _ fun j _ => hint j, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hL, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end SingleParabolic

section Symmetrization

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
  {β : ∀ i, (Fin (n i) → ℝ) → ℝ} {κ : ℝ≥0}
  {m : I → ℕ} {er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)}
  {T : I → I → Type} [∀ i i', Fintype (T i i')]
  {w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
  {cw : ∀ i i', T i i' → (M i' ⟶ M i)}

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **One component of a symmetrized wave packet.** For a generator `y ↦ c(y) • h` on the
relative parameters of `P i₀`, with `h` the class of the restriction of `v ∈ A^2_{P i₀}`, the
`i`-th component `y ↦ κ⁻¹ ∑_t c(τ_t⁻¹ y) • M(w_t, i er(τ_t⁻¹ y)) h` of its symmetrization is a
finite combination `∑_q c'_q(y) • [ψ_q]` of square-integrable inducing forms of `P i` with smooth
compactly supported coefficients, and, for Eisenstein continuations `E'` of the `ψ_q`, the
functional equation `E(v, λ) = ∑_q coeff_q(λ) E(ψ_q, w_t λ)` and the substitutions `y = τ_t x`
give `∫ ∑_q c'_q E'_q(i er(y)) d(κ dy) = |T i₀ i| ∫ c(x) E(v, i er(x)) dx`. -/
theorem exists_relativeSymmetrizedComponent (hA : ∀ i, IsSplitTorus (A i).toGrp)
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
    (hκ : κ ≠ 0)
    (hwc : ∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t))
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i'))
    (hMop : ∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i)
      (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
      (e i) (e i') (β i) (β i') (Mop i i' t))
    (τL : ∀ i i', T i i' → (Fin (m i) → ℝ) ≃L[ℝ] (Fin (m i') → ℝ))
    (hτL : ∀ i i' t y, (er i' (τL i i' t y) : RealCharacterParameter F (P i')) =
      realWeylParameter (l i) (cw i i' t) (π i') (er i y))
    (hτm : ∀ i i' t, MeasurePreserving (τL i i' t) (spectralMeasure (m i))
      (spectralMeasure (m i')))
    (i₀ i : I) {v : AdelicGroupPoints F G → ℂ}
    (hv : IsSquareIntegrableInducedForm K (hK i₀).isCompact rho hsmooth hcalc (p i₀) (iU i₀)
      (l i₀) v)
    (h : inducedHilbertSpace K (hK i₀).isCompact rho hsmooth hcalc (p i₀) (iU i₀) (l i₀)
      (μM i₀) (e i₀) (β i₀))
    (hh : ⇑(h : Lp ℂ 2 (inducedL2Measure K (hK i₀).isCompact (l i₀) (μM i₀) (e i₀) (β i₀)))
      =ᵐ[inducedL2Measure K (hK i₀).isCompact (l i₀) (μM i₀) (e i₀) (β i₀)]
        inducedRestriction K (p i₀) (l i₀) v)
    {c : (Fin (m i₀) → ℝ) → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcc : HasCompactSupport c)
    (Ec : ComplexCharacterParameter F (P i₀) → AdelicGroupPoints F G → ℂ)
    (Dc : Set (ComplexCharacterParameter F (P i₀)))
    (hDc : Set.range (imaginaryParameter F (P i₀)) ⊆ Dc)
    (hEc : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => Ec lam g) Dc)
    (hregc : ∃ R : ℝ, ∀ lam, (r i₀).IsRegularParameter (hA i₀) (hT i₀) R lam →
      Ec lam = (hK i₀).eisensteinSeries v lam) :
    ∃ (k' : ℕ) (v' : Fin k' → AdelicGroupPoints F G → ℂ) (c' : Fin k' → (Fin (m i) → ℝ) → ℂ)
      (hm : ∀ q, MemLp (inducedRestriction K (p i) (l i) (v' q)) 2
        (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)))
      (E' : Fin k' → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
      (D' : Set (ComplexCharacterParameter F (P i))),
      (∀ q, IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
        (l i) (v' q)) ∧
      (∀ q, ContDiff ℝ (⊤ : ℕ∞) (c' q) ∧ HasCompactSupport (c' q)) ∧
      IsEisensteinContinuation (hK i) (r i) (hA i) (hT i) v' E' D' ∧
      (∀ y, ((∑ t, ((κ : ℂ))⁻¹ • c ((τL i₀ i t).symm y) •
          Mop i₀ i t ((e i₀).symm (er i₀ ((τL i₀ i t).symm y) : RealCharacterParameter F (P i₀)))
            h : inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
              (μM i) (e i) (β i)) :
          Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i))) =
        ∑ q, c' q y • (hm q).toLp _) ∧
      ∀ g, ∫ y, ∑ q, c' q y *
          E' q (imaginaryParameter F (P i) (er i y : RealCharacterParameter F (P i))) g
          ∂((κ : ℝ≥0∞) • spectralMeasure (m i)) =
        (Fintype.card (T i₀ i) : ℂ) * ∫ x, c x *
          Ec (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀))) g
          ∂spectralMeasure (m i₀) := by
  classical
  have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hL' : ∀ φ, IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i)
      (iU i) (l i) φ → MemLp (inducedRestriction K (p i) (l i) φ) 2
        (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)) :=
    fun φ hφ => inducedRestrictionMemLp F G (P i) (M i) (U i) (A i) (p i) (iU i) (l i) (a i)
      (r i) (hA i) (hT i) (π i) hG (hU i) (hiso i) (hπ i) K (hK i) rho hsmooth hcalc hKmax hrho
      (μM i) (hμ i) (e i) (β i) (hβ i).1 (hβ i).2.1 (hβ i).2.2.1 φ hφ
  have hEx (t : T i₀ i) := intertwiningSquareIntegrableExpansion F G (P i₀) (M i₀) (U i₀) (P i)
    (M i) (U i) (A i₀) (A i) (p i₀) (iU i₀) (l i₀) (a i₀) (r i₀) (hA i₀) (hT i₀) (p i) (iU i)
    (l i) (a i) (r i) (π i) (w i₀ i t) (cw i₀ i t) hG (hU i₀) (hU i) (hiso i) (hπ i)
    (hwc i₀ i t) K (hK i₀) (hK i) rho hsmooth hcalc v hKmax hrho hv
  choose mexp ψ coeff Dm hψ hDm hcoeff R₀ hR using hEx
  let hm (t : T i₀ i) (q : Fin (mexp t)) := hL' (ψ t q) (hψ t q)
  let b (t : T i₀ i) (q : Fin (mexp t)) : inducedHilbertSpace K (hK i).isCompact rho hsmooth
      hcalc (p i) (iU i) (l i) (μM i) (e i) (β i) :=
    ⟨(hm t q).toLp _, toLp_mem_inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc
      (p i) (iU i) (l i) (μM i) (e i) (β i) (hψ t q) (hm t q)⟩
  have hMap (t : T i₀ i) (x : Fin (m i₀) → ℝ) :
      Mop i₀ i t ((e i₀).symm (er i₀ x : RealCharacterParameter F (P i₀))) h =
        ∑ q, coeff t q (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀)))
          • b t q := by
    apply Subtype.ext
    have hx := map_eq_sum_smul_toLp_of_isImaginaryIntertwiningOperator (Mop i₀ i t)
      (hMop i₀ i t) hv (hψ t) (hDm t) (hcoeff t) ⟨R₀ t, hR t⟩ (hm t) h hh
      ((e i₀).symm (er i₀ x : RealCharacterParameter F (P i₀)))
    rw [LinearEquiv.apply_symm_apply] at hx
    rw [hx, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rfl
  have hsmo (t : T i₀ i) (q : Fin (mexp t)) : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin (m i₀) → ℝ =>
      coeff t q (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀))) :=
    contDiff_comp_imaginaryParameter_relative (e i₀) (er i₀) (hcoeff t q) (hDm t)
  let C (t : T i₀ i) (q : Fin (mexp t)) (y : Fin (m i) → ℝ) : ℂ :=
    c ((τL i₀ i t).symm y) * coeff t q (imaginaryParameter F (P i₀)
      (er i₀ ((τL i₀ i t).symm y) : RealCharacterParameter F (P i₀)))
  have hC (t : T i₀ i) (q : Fin (mexp t)) :
      ContDiff ℝ (⊤ : ℕ∞) (C t q) ∧ HasCompactSupport (C t q) := by
    have hτs : ContDiff ℝ (⊤ : ℕ∞) (τL i₀ i t).symm :=
      (τL i₀ i t).symm.toContinuousLinearMap.contDiff
    exact ⟨(hc.comp hτs).mul ((hsmo t q).comp hτs),
      (hcc.comp_homeomorph (τL i₀ i t).symm.toHomeomorph).mul_right⟩
  have htransport (t : T i₀ i) (y : Fin (m i) → ℝ) :
      c ((τL i₀ i t).symm y) • Mop i₀ i t ((e i₀).symm
        (er i₀ ((τL i₀ i t).symm y) : RealCharacterParameter F (P i₀))) h =
        ∑ q, C t q y • b t q := by
    rw [hMap, Finset.smul_sum]
    simp only [smul_smul, C]
  let J := Σ t : T i₀ i, Fin (mexp t)
  let idx := Fintype.equivFin J
  let v' (q : Fin (Fintype.card J)) := ψ (idx.symm q).1 (idx.symm q).2
  let c' (q : Fin (Fintype.card J)) (y : Fin (m i) → ℝ) :=
    ((κ : ℂ))⁻¹ * C (idx.symm q).1 (idx.symm q).2 y
  let hm' (q : Fin (Fintype.card J)) := hm (idx.symm q).1 (idx.symm q).2
  have hv' (q : Fin (Fintype.card J)) := hψ (idx.symm q).1 (idx.symm q).2
  obtain ⟨E', D', hcont⟩ := (eisensteinTruncationImaginaryInputs_of_uniformAsymptotics
    localTruncatedEisensteinFamilyUniformAsymptotics).2.1 F G (P i) (M i) (U i) (A i) (p i)
    (iU i) (l i) (a i) (r i) (hA i) (hT i) hG (hU i) K (hK i) rho hsmooth hcalc hKmax hrho _ v'
    hv'
  refine ⟨Fintype.card J, v', c', hm', E', D', hv',
    fun q => ⟨contDiff_const.mul (hC _ _).1, (hC _ _).2.mul_left⟩, hcont, ?_, ?_⟩
  · intro y
    have hsum : (∑ t : T i₀ i, ((κ : ℂ))⁻¹ • ∑ q, C t q y • b t q) =
        ∑ q, c' q y • b (idx.symm q).1 (idx.symm q).2 := by
      let dd (z : J) := (((κ : ℂ))⁻¹ * C z.1 z.2 y) • b z.1 z.2
      calc
        _ = ∑ z, dd z := by
          simp only [Finset.smul_sum, smul_smul]
          exact (Fintype.sum_sigma' fun t q => (((κ : ℂ))⁻¹ * C t q y) • b t q).symm
        _ = _ := by
          rw [← idx.sum_comp (fun q => c' q y • b (idx.symm q).1 (idx.symm q).2)]
          exact Finset.sum_congr rfl fun z _ => congrArg dd (idx.symm_apply_apply z).symm
    simp only [htransport]
    rw [hsum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rfl
  · intro g
    have hfun (t : T i₀ i) (x : Fin (m i₀) → ℝ) :
        Ec (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀))) g =
          ∑ q : Fin (mexp t), coeff t q
            (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀))) *
            E' (idx ⟨t, q⟩) (imaginaryParameter F (P i)
              (er i (τL i₀ i t x) : RealCharacterParameter F (P i))) g := by
      have hregJ (q : Fin (mexp t)) : ∃ R' : ℝ, ∀ lam,
          (r i).IsRegularParameter (hA i) (hT i) R' lam →
            E' (idx ⟨t, q⟩) lam = (hK i).eisensteinSeries (ψ t q) lam := by
        have hV' : v' (idx ⟨t, q⟩) = ψ t q :=
          congrArg (fun z : J => ψ z.1 z.2) (idx.symm_apply_apply ⟨t, q⟩)
        simpa only [hV'] using hcont.2.2 (idx ⟨t, q⟩)
      have himag : weylParameter (l i₀) (cw i₀ i t) (π i)
          (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀))) =
          imaginaryParameter F (P i) (er i (τL i₀ i t x) : RealCharacterParameter F (P i)) := by
        rw [weylParameter_imaginaryParameter, hτL]
      have heq := eisensteinFunctionalEquation.{0} F G (P i₀) (M i₀) (U i₀) (P i) (M i) (U i)
        (A i₀) (A i) (p i₀) (iU i₀) (l i₀) (a i₀) (r i₀) (hA i₀) (hT i₀) (p i) (iU i) (l i)
        (a i) (r i) (hA i) (hT i) (π i) (w i₀ i t) (cw i₀ i t) hG (hU i₀) (hU i) (hπ i)
        (hwc i₀ i t) K (hK i₀) (hK i) rho hsmooth hcalc v hKmax hrho hv.1 Ec Dc hEc hregc
        (mexp t) (ψ t) (coeff t) (Dm t) (fun q => (hψ t q).1) (hcoeff t) ⟨R₀ t, hR t⟩
        (fun q => E' (idx ⟨t, q⟩)) D' (fun q => hcont.2.1 (idx ⟨t, q⟩)) hregJ _
        ⟨hDc ⟨_, rfl⟩, hDm t ⟨_, rfl⟩⟩ (by rw [himag]; exact hcont.1 ⟨_, rfl⟩) g
      simpa only [himag] using heq
    have hpt (y : Fin (m i) → ℝ) :
        ∑ q, c' q y *
          E' q (imaginaryParameter F (P i) (er i y : RealCharacterParameter F (P i))) g =
          ∑ t, ((κ : ℂ))⁻¹ * (c ((τL i₀ i t).symm y) *
            Ec (imaginaryParameter F (P i₀)
              (er i₀ ((τL i₀ i t).symm y) : RealCharacterParameter F (P i₀))) g) := by
      rw [← idx.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hfun t, ContinuousLinearEquiv.apply_symm_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hcI : c' (idx ⟨t, q⟩) y = ((κ : ℂ))⁻¹ * C t q y :=
        congrArg (fun z : J => ((κ : ℂ))⁻¹ * C z.1 z.2 y) (idx.symm_apply_apply ⟨t, q⟩)
      rw [hcI]
      simp only [C]
      ring
    have hint (t : T i₀ i) : Integrable (fun y => ((κ : ℂ))⁻¹ * (c ((τL i₀ i t).symm y) *
        Ec (imaginaryParameter F (P i₀)
          (er i₀ ((τL i₀ i t).symm y) : RealCharacterParameter F (P i₀))) g))
        (spectralMeasure (m i)) := by
      have hcont0 : Continuous fun x : Fin (m i₀) → ℝ => c x *
          Ec (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀))) g :=
        hc.continuous.mul
          (contDiff_comp_imaginaryParameter_relative (e i₀) (er i₀) (hEc g) hDc).continuous
      refine (integrable_spectralMeasure_of_continuous
        (hcont0.comp (τL i₀ i t).symm.continuous) ?_).const_mul _
      exact (hcc.comp_homeomorph (τL i₀ i t).symm.toHomeomorph).mul_right
    have hterm (t : T i₀ i) : ∫ y, ((κ : ℂ))⁻¹ * (c ((τL i₀ i t).symm y) *
        Ec (imaginaryParameter F (P i₀)
          (er i₀ ((τL i₀ i t).symm y) : RealCharacterParameter F (P i₀))) g)
        ∂spectralMeasure (m i) = ((κ : ℂ))⁻¹ * ∫ x, c x *
          Ec (imaginaryParameter F (P i₀) (er i₀ x : RealCharacterParameter F (P i₀))) g
          ∂spectralMeasure (m i₀) := by
      rw [integral_const_mul]
      congr 1
      have hτe : MeasurePreserving (τL i₀ i t).toHomeomorph.toMeasurableEquiv
          (spectralMeasure (m i₀)) (spectralMeasure (m i)) := hτm i₀ i t
      rw [← hτe.integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_smul_measure,
      integral_finsetSum _ fun t _ => hint t]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.coe_toReal]
    rw [Complex.real_smul]
    field_simp

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Symmetrized wave packets.** Every single-generator wave packet
`Θ(g) = ∫ c(x) E(v, i er(x))(g) dx` of `P i₀` is the relative transform of a smooth compactly
supported Weyl-compatible family: the symmetrization
`Φ_i(y) = κ⁻¹ ∑_{t ∈ T i₀ i} c(τ_t⁻¹ y) • M(w_t, i er(τ_t⁻¹ y)) [v]`. Its symmetry follows from
the composition of the Weyl maps and the cocycle relation; its transform is `Θ` by the
functional equation and `∑_i |T i₀ i| / n_{P i} = 1`. -/
theorem exists_relativeSymmetrizedWavePacket (hA : ∀ i, IsSplitTorus (A i).toGrp)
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
    (hκ : κ ≠ 0)
    (hwc : ∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t))
    (hinj : ∀ i i', Function.Injective (fun t => weylParameter (l i) (cw i i' t) (π i')))
    (hsurj : ∀ i i', ∀ s ∈ weylParameterSet (p i) (l i) (p i') (l i') (π i'),
      ∃ t, weylParameter (l i) (cw i i' t) (π i') = s)
    {τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)}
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
    (i₀ : I) {v : AdelicGroupPoints F G → ℂ}
    (hv : IsSquareIntegrableInducedForm K (hK i₀).isCompact rho hsmooth hcalc (p i₀) (iU i₀)
      (l i₀) v)
    {c : (Fin (m i₀) → ℝ) → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hcc : HasCompactSupport c)
    (Ec : ComplexCharacterParameter F (P i₀) → AdelicGroupPoints F G → ℂ)
    (Dc : Set (ComplexCharacterParameter F (P i₀)))
    (hDc : Set.range (imaginaryParameter F (P i₀)) ⊆ Dc)
    (hEc : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => Ec lam g) Dc)
    (hregc : ∃ R : ℝ, ∀ lam, (r i₀).IsRegularParameter (hA i₀) (hT i₀) R lam →
      Ec lam = (hK i₀).eisensteinSeries v lam) :
    ∃ Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m
        (fun i => ∑ i', Fintype.card (T i i')) κ,
      Φ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m
        (fun i => ∑ i', Fintype.card (T i i')) κ hκ T er τ hτ Mop ∧
      ∃ (k : I → ℕ) (v' : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
        (c' : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ),
        IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m
          (fun i => ∑ i', Fintype.card (T i i')) κ k v' c' Φ ∧
        ∃ (E' : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
          (D' : ∀ i, Set (ComplexCharacterParameter F (P i))),
          (∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D' i) ∧
          (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E' i j lam g) (D' i)) ∧
          (∀ i j, ∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
            E' i j lam = (hK i).eisensteinSeries (v' i j) lam) ∧
          ∀ g, relativeTransformSum er (fun i => ∑ i', Fintype.card (T i i')) κ c' E' g =
            ∫ x, c x * Ec (imaginaryParameter F (P i₀)
              (er i₀ x : RealCharacterParameter F (P i₀))) g ∂spectralMeasure (m i₀) := by
  classical
  have hnP (i : I) : (∑ i', Fintype.card (T i i')) ≠ 0 := by
    have := nonempty_self T cw hsurj i
    exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i, Finset.mem_univ _, Fintype.card_pos⟩).ne'
  have hL₀ := inducedRestrictionMemLp F G (P i₀) (M i₀) (U i₀) (A i₀) (p i₀) (iU i₀) (l i₀)
    (a i₀) (r i₀) (hA i₀) (hT i₀) (π i₀) hG (hU i₀) (hiso i₀) (hπ i₀) K (hK i₀) rho hsmooth hcalc
    hKmax hrho (μM i₀) (hμ i₀) (e i₀) (β i₀) (hβ i₀).1 (hβ i₀).2.1 (hβ i₀).2.2.1 v hv
  let h : inducedHilbertSpace K (hK i₀).isCompact rho hsmooth hcalc (p i₀) (iU i₀) (l i₀)
      (μM i₀) (e i₀) (β i₀) :=
    ⟨hL₀.toLp _, toLp_mem_inducedHilbertSpace K (hK i₀).isCompact rho hsmooth hcalc (p i₀)
      (iU i₀) (l i₀) (μM i₀) (e i₀) (β i₀) hv hL₀⟩
  have hh : ⇑(h : Lp ℂ 2 (inducedL2Measure K (hK i₀).isCompact (l i₀) (μM i₀) (e i₀) (β i₀)))
      =ᵐ[inducedL2Measure K (hK i₀).isCompact (l i₀) (μM i₀) (e i₀) (β i₀)]
        inducedRestriction K (p i₀) (l i₀) v := hL₀.coeFn_toLp
  have hτ₀ (i i' : I) (t : T i i') := exists_relativeWeylCoordinate_linearEquiv (r i) (r i')
    (hπ i') (hwc i i' t) (er i) (er i') (τ i i' t) (hτrel i i' t)
  choose τL hτLeq using hτ₀
  have hτL : ∀ i i' t y, (er i' (τL i i' t y) : RealCharacterParameter F (P i')) =
      realWeylParameter (l i) (cw i i' t) (π i') (er i y) := fun i i' t y => by
    rw [hτLeq]; exact hτrel i i' t y
  have hτm : ∀ i i' t, MeasurePreserving (τL i i' t) (spectralMeasure (m i))
      (spectralMeasure (m i')) := fun i i' t => by
    have h1 : MeasurePreserving ((τL i i' t).toLinearEquiv.toLinearMap) volume volume := by
      have h2 : ⇑((τL i i' t).toLinearEquiv.toLinearMap) = τ i i' t := funext (hτLeq i i' t)
      rw [h2]; exact hτ i i' t
    exact measurePreserving_spectralMeasure_of_linearMap _ h1
  have hcomp (i : I) := exists_relativeSymmetrizedComponent hA hT hG hU hiso hπ hK rho hsmooth
    hcalc hKmax hrho hμ hβ hκ hwc Mop hMop τL hτL hτm i₀ i hv h hh hc hcc Ec Dc hDc hEc hregc
  choose k v' c' hm E' D' hv' hc' hcont hrep hθ using hcomp
  let Fi (i : I) (y : Fin (m i) → ℝ) : inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc
      (p i) (iU i) (l i) (μM i) (e i) (β i) :=
    ∑ t, ((κ : ℂ))⁻¹ • c ((τL i₀ i t).symm y) •
      Mop i₀ i t ((e i₀).symm (er i₀ ((τL i₀ i t).symm y) : RealCharacterParameter F (P i₀))) h
  have hF (i : I) : MemLp (Fi i) 2 (((((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ *
      (κ : ℝ≥0∞)) • spectralMeasure (m i)) := by
    let b' (q : Fin (k i)) : inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i)
        (iU i) (l i) (μM i) (e i) (β i) :=
      ⟨(hm i q).toLp _, toLp_mem_inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i)
        (iU i) (l i) (μM i) (e i) (β i) (hv' i q) (hm i q)⟩
    have heq : Fi i = fun y => ∑ q, c' i q y • b' q := funext fun y => Subtype.ext
      ((hrep i y).trans (by rw [Submodule.coe_sum]; simp only [Submodule.coe_smul]; rfl))
    have hfin : (((∑ i', Fintype.card (T i i') : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hnP i)) ENNReal.coe_ne_top
    rw [heq]
    exact memLp_finsetSum (f := fun q y => c' i q y • b' q) Finset.univ fun q _ =>
      memLp_smul_spectralMeasure hfin ((hc' i q).1.continuous.smul continuous_const)
        (HasCompactSupport.smul_right (f' := fun _ => b' q) (hc' i q).2)
  let Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m
      (fun i => ∑ i', Fintype.card (T i i')) κ :=
    WithLp.toLp 2 fun i => (hF i).toLp (Fi i)
  refine ⟨Φ, ?_, k, v', c', ?_, E', D', fun i => (hcont i).1, fun i => (hcont i).2.1,
    fun i => (hcont i).2.2, ?_⟩
  · intro i i' t
    have hc0 (j : I) : (((∑ i', Fintype.card (T j i') : ℕ) : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.coe_ne_zero.2 hκ)
    have h1 := (tendsto_ae_smul_spectralMeasure (hτ i i' t) (hc0 i')).eventually
      (hF i').coeFn_toLp
    have h2 := ae_spectralMeasure_le_smul (m i) (hc0 i) (hF i).coeFn_toLp
    have hφex := exists_equiv_postcomp hπ T w cw hwc hinj hsurj i₀ t
    let φ := hφex.choose
    have hφ : ∀ s, weylParameter (l i₀) (cw i₀ i' (φ s)) (π i') =
        weylParameter (l i₀) (cw i i' t ≫ cw i₀ i s) (π i') := hφex.choose_spec
    have hco (s : T i₀ i) (x : Fin (m i₀) → ℝ) :
        τL i₀ i' (φ s) x = τL i i' t (τL i₀ i s x) := by
      have hreal := realWeylParameter_eq_comp_of_weylParameter <| (hφ s).trans
        (weylParameter_comp (l i₀) (cw i₀ i s) (π i) (l i) (cw i i' t) (π i') (hπ i)).symm
      apply (er i').injective
      apply Subtype.ext
      rw [hτL, hτL, hτL, hreal, LinearMap.comp_apply]
    have hτφ (s : T i₀ i) (y : Fin (m i) → ℝ) :
        (τL i₀ i' (φ s)).symm (τ i i' t y) = (τL i₀ i s).symm y := by
      apply (τL i₀ i' (φ s)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hco, ContinuousLinearEquiv.apply_symm_apply,
        hτLeq]
    have hMφ (s : T i₀ i) (x : Fin (m i₀) → ℝ) :
        Mop i₀ i' (φ s) ((e i₀).symm (er i₀ x : RealCharacterParameter F (P i₀))) h =
          Mop i i' t ((e i).symm (er i (τL i₀ i s x) : RealCharacterParameter F (P i)))
            (Mop i₀ i s ((e i₀).symm (er i₀ x : RealCharacterParameter F (P i₀))) h) := by
      have hx := map_comp_of_isImaginaryIntertwiningOperator (r := r i₀) (r' := r i)
        (r'' := r i') (hA := hA i₀) (hT := hT i₀) (hA' := hA i) (hT' := hT i) (hA'' := hA i')
        (hT'' := hT i') intertwiningSquareIntegrableExpansion intertwiningCocycle.{0}
        intertwiningRepresentativeIndependence inducedRestrictionMemLp hG (hU i₀) (hU i) (hU i')
        (hiso i₀) (hiso i) (hiso i') (hπ i) (hπ i') hKmax hrho (hμ i) (hμ i') (hβ i) (hβ i')
        (hwc i₀ i s) (hwc i i' t) (hwc i₀ i' (φ s)) (hφ s) (Mop i₀ i s) (hMop i₀ i s)
        (Mop i i' t) (hMop i i' t) (Mop i₀ i' (φ s)) (hMop i₀ i' (φ s)) hv h hh
        ((e i₀).symm (er i₀ x : RealCharacterParameter F (P i₀)))
      rw [hx, LinearEquiv.apply_symm_apply, ← hτL]
    have hpt (y : Fin (m i) → ℝ) : Fi i' (τ i i' t y) =
        Mop i i' t ((e i).symm (er i y : RealCharacterParameter F (P i))) (Fi i y) := by
      simp only [Fi]
      rw [← φ.sum_comp, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hτφ, hMφ, ContinuousLinearEquiv.apply_symm_apply, map_smul, map_smul]
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.trans ((hpt y).trans (congrArg _ hy2.symm))
  · refine ⟨hv', hc', fun i => ?_⟩
    filter_upwards [(hF i).coeFn_toLp] with y hy
    have hs := (sum_smul_toLp_mem_inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i)
      (iU i) (l i) (μM i) (e i) (β i) (hv' i) (hm i) (fun q => c' i q y)).2
    have heq : ((Φ i y : inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i)
        (l i) (μM i) (e i) (β i)) :
          Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i))) =
        ∑ q, c' i q y • (hm i q).toLp _ := (congrArg Subtype.val hy).trans (hrep i y)
    rw [heq]
    exact hs
  · intro g
    have hcard := sum_card_row_div_eq_one hπ T w cw hwc hinj hsurj i₀
    unfold relativeTransformSum
    calc _ = ∑ i, ((∑ i', Fintype.card (T i i') : ℕ) : ℂ)⁻¹ *
          ((Fintype.card (T i₀ i) : ℂ) * ∫ x, c x * Ec (imaginaryParameter F (P i₀)
            (er i₀ x : RealCharacterParameter F (P i₀))) g ∂spectralMeasure (m i₀)) :=
          Finset.sum_congr rfl fun i _ => by rw [hθ i g]
      _ = (∑ i, (Fintype.card (T i₀ i) : ℂ) / ((∑ i', Fintype.card (T i i') : ℕ) : ℂ)) *
          ∫ x, c x * Ec (imaginaryParameter F (P i₀)
            (er i₀ x : RealCharacterParameter F (P i₀))) g ∂spectralMeasure (m i₀) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hcard, one_mul]

omit [IsAffineHom G.X.hom] [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (U i).X.left] [∀ i, IsClosedImmersion (p i).hom.hom.left] in
/-- The relative transform of a smooth compactly supported family is the sum over `i` and `j`
of the single-generator wave packets with coefficients `n_{P i}⁻¹ κ c i j`. -/
theorem relativeTransformSum_eq_sum
    (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)) {nP : I → ℕ} {k : I → ℕ}
    {c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ}
    (hc : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (c i j) ∧ HasCompactSupport (c i j))
    {E : ∀ i, Fin (k i) → ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ}
    {D : ∀ i, Set (ComplexCharacterParameter F (P i))}
    (hD : ∀ i, Set.range (imaginaryParameter F (P i)) ⊆ D i)
    (hE : ∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (D i))
    (g : AdelicGroupPoints F G) :
    relativeTransformSum er nP κ c E g = ∑ i, ∑ j, ∫ z, ((nP i : ℂ))⁻¹ * (κ : ℂ) * c i j z *
      E i j (imaginaryParameter F (P i) (er i z : RealCharacterParameter F (P i))) g
        ∂spectralMeasure (m i) := by
  have hint (i : I) (j : Fin (k i)) : Integrable (fun z => c i j z *
      E i j (imaginaryParameter F (P i) (er i z : RealCharacterParameter F (P i))) g)
      (spectralMeasure (m i)) :=
    integrable_spectralMeasure_of_continuous ((hc i j).1.continuous.mul
      (contDiff_comp_imaginaryParameter_relative (e i) (er i) (hE i j g) (hD i)).continuous)
      (hc i j).2.mul_right
  unfold relativeTransformSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_finsetSum _ fun j _ => hint i j, Finset.smul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.coe_toReal, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  ring

omit [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left] [∀ i, (μM i).IsHaarMeasure] in
/-- **The range of an abstract relative transform.** Let `Ē : V → L²([G])` be a linear isometry
on a subspace `V` of an inner product space, with closed range, `Sm ⊆ V` with dense span, such
that every single-generator wave packet of
every `P i` in the coordinates `er i` is `Ē x` for some `x` (`hcore`), and `Ē x` is a finite sum
of such wave packets for `x ∈ Sm` (`hsm`). If the `P i` are associate, the range of `Ē` is the
closure of the span of the wave packets of `P i₀`, for each `i₀`: wave packets of `P i` lie in
`L²_𝒫([G])` by association, and wave packets of `P i₀` in arbitrary coordinates are sums of
single-generator wave packets in the coordinates `er i₀`. -/
theorem range_eq_parabolicSpectrum_of_core (hA : ∀ i, IsSplitTorus (A i).toGrp)
    (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp) (hG : IsConnectedReductive G)
    (hU : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i))
    (hK : ∀ i, IsIwasawaCompact (p i) K) (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (P₀ : GroupScheme (Spec (CommRingCat.of F))) [IsAffine P₀.X.left] (p₀ : P₀ ⟶ G)
    [IsClosedImmersion p₀.hom.hom.left] (hmin : IsMinimalParabolicSubgroup p₀)
    (hK₀ : IsIwasawaCompact p₀ K)
    (hP₀ : ∀ i, SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range (p i))
    (hW : ∀ i i', ∃ (w' : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c' : M i' ⟶ M i),
      IsWeylConjugation (p i) (l i) (p i') (l i') w' c')
    (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Submodule ℂ H}
    (Ebar : V →ₗᵢ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))
    (hclosed : IsClosed (LinearMap.range Ebar.toLinearMap :
      Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))))
    (Sm : Set V) (hd : (Submodule.span ℂ Sm).topologicalClosure = ⊤)
    (hcore : ∀ i (v : AdelicGroupPoints F G → ℂ) (c : (Fin (m i) → ℝ) → ℂ)
      (E : ComplexCharacterParameter F (P i) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (P i))),
      IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) v →
      ContDiff ℝ (⊤ : ℕ∞) c → HasCompactSupport c →
      Set.range (imaginaryParameter F (P i)) ⊆ D →
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R : ℝ, ∀ lam, (r i).IsRegularParameter (hA i) (hT i) R lam →
        E lam = (hK i).eisensteinSeries v lam) →
      ∃ x : V, ⇑(Ebar x) =ᵐ[RestrictionSplitCentre.canonicalMeasure F G] fun y =>
        ∫ z, c z * E (imaginaryParameter F (P i) (er i z : RealCharacterParameter F (P i))) y.out
          ∂spectralMeasure (m i))
    (hsm : ∀ x ∈ Sm, ∃ (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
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
      ⇑(Ebar x) =ᵐ[RestrictionSplitCentre.canonicalMeasure F G] fun y => ∑ i, ∑ j,
        ∫ z, c i j z *
          E i j (imaginaryParameter F (P i) (er i z : RealCharacterParameter F (P i))) y.out
          ∂spectralMeasure (m i))
    (i₀ : I) :
    LinearMap.range Ebar.toLinearMap =
      parabolicSpectrum (hK i₀) rho hsmooth hcalc (iU i₀) (l i₀) (r i₀) (hA i₀) (hT i₀) := by
  classical
  apply le_antisymm
  · have hmem : ∀ x ∈ Sm, Ebar x ∈
        parabolicSpectrum (hK i₀) rho hsmooth hcalc (iU i₀) (l i₀) (r i₀) (hA i₀) (hT i₀) := by
      intro x hx
      obtain ⟨k, v, c, E, D, hv, hc, hD, hE, hreg, hxeq⟩ := hsm x hx
      have hcore' (i : I) (j : Fin (k i)) := hcore i (v i j) (c i j) (E i j) (D i) (hv i j)
        (hc i j).1 (hc i j).2 (hD i) (hE i j) (hreg i j)
      choose xs hxs using hcore'
      have heq : Ebar x = ∑ i, ∑ j, Ebar (xs i j) := by
        apply Lp.ext
        exact hxeq.trans (coeFn_sum_ae (fun i => ∑ j, Ebar (xs i j))
          (fun i => coeFn_sum_ae (fun j => Ebar (xs i j)) (hxs i))).symm
      rw [heq]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      obtain ⟨w', c', hw'⟩ := hW i i₀
      exact relativeWavePacketAssociation F G hG K rho hsmooth hcalc hKmax hrho P₀ p₀ hmin hK₀
        (P i) (M i) (U i) (A i) (p i) (iU i) (l i) (a i) (r i) (hA i) (hT i) (hP₀ i) (hU i)
        (hK i) (P i₀) (M i₀) (U i₀) (A i₀) (p i₀) (iU i₀) (l i₀) (a i₀) (r i₀) (hA i₀) (hT i₀)
        (hP₀ i₀) (hU i₀) (hK i₀) w' c' hw' _
        (isRelativeWavePacket_single (hK i) rho hsmooth hcalc (iU i) (l i) (r i) (hA i) (hT i)
          (er i) (hv i j) (hc i j).1 (hc i j).2 (hD i) (hE i j) (hreg i j))
        (Ebar (xs i j)) (hxs i j)
    have hQ : IsClosed ((parabolicSpectrum (hK i₀) rho hsmooth hcalc (iU i₀) (l i₀) (r i₀)
        (hA i₀) (hT i₀)) : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) :=
      Submodule.isClosed_topologicalClosure _
    have hle : (Submodule.span ℂ Sm).topologicalClosure ≤
        (parabolicSpectrum (hK i₀) rho hsmooth hcalc (iU i₀) (l i₀) (r i₀) (hA i₀)
          (hT i₀)).comap Ebar.toLinearMap :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hmem)
        (hQ.preimage Ebar.continuous)
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
    have hx : x ∈ (Submodule.span ℂ Sm).topologicalClosure := by
      rw [hd]; exact Submodule.mem_top
    exact hle hx
  · refine Submodule.topologicalClosure_minimal _ ?_ hclosed
    rw [Submodule.span_le]
    rintro f ⟨Θ, hΘ, hf⟩
    obtain ⟨k, v, c, E, D, hv, hc, hD, hE, hreg, hΘeq⟩ := exists_wavePacket_coordinates (hK i₀)
      rho hsmooth hcalc (iU i₀) (l i₀) (r i₀) (hA i₀) (hT i₀) (e i₀) (er i₀) hΘ
    have hcore' (j : Fin k) := hcore i₀ (v j) (c j) (E j) D (hv j) (hc j).1 (hc j).2 hD (hE j)
      (hreg j)
    choose xs hxs using hcore'
    refine LinearMap.mem_range.2 ⟨∑ j, xs j, ?_⟩
    show Ebar (∑ j, xs j) = f
    rw [map_sum]
    apply Lp.ext
    exact (coeFn_sum_ae _ hxs).trans
      (hf.trans (Filter.Eventually.of_forall fun y => hΘeq y.out)).symm

end Symmetrization

end Langlands.Global
