import Langlands.Covering.GenuineBorelIntertwiningUnipotent
import Langlands.Global.RankinSelberg.AdelicDiagonalUnipotentModulus
import Langlands.Global.AdeleQuotientCompactProof

/-! # The Borel intertwining integrals under diagonal elements of the cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open scoped NNReal ENNReal

universe u v

variable {r : ℕ}

section DiagonalConj

variable {R : Type u} [CommRing R]

/-- Conjugating by the diagonal matrix `D = diag(t)` multiplies the entry `(i, j)` by
`t_i⁻¹ t_j`. -/
theorem diagonalMatrixUnits_inv_conj_apply (t : Fin r → Rˣ) (g : GL (Fin r) R) (i j : Fin r) :
    (((GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ * g *
        GroupScheme.GeneralLinear.diagonalMatrixUnits R t : GL (Fin r) R) :
        Matrix (Fin r) (Fin r) R) i j =
      (((t i)⁻¹ : Rˣ) : R) * (g : Matrix (Fin r) (Fin r) R) i j * (t j : R) := by
  rw [← map_inv]
  simp only [Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Pi.inv_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

variable (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)

/-- Conjugation `a ↦ D⁻¹ a D` of a pattern subgroup by the diagonal matrix `D = diag(t)`. It
multiplies the entry `(i, j)` by `t_i⁻¹ t_j`. -/
def patternDiagonalConj (t : Fin r → Rˣ) :
    unitriangularPattern (R := R) P hP →* unitriangularPattern (R := R) P hP where
  toFun a := ⟨⟨(GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ * a.val.val *
      GroupScheme.GeneralLinear.diagonalMatrixUnits R t, by
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · change ((_ * _ * _ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) i j = 0
      rw [diagonalMatrixUnits_inv_conj_apply, a.val.property.1 hji, mul_zero, zero_mul]
    · change ((_ * _ * _ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) i i = 1
      rw [diagonalMatrixUnits_inv_conj_apply, a.val.property.2 i, mul_one, Units.inv_mul]⟩,
    fun ij hij => by
      change ((_ * _ * _ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) ij.val.1 ij.val.2 = 0
      rw [diagonalMatrixUnits_inv_conj_apply]
      have h := a.property ij hij
      change (a.val.val : Matrix (Fin r) (Fin r) R) ij.val.1 ij.val.2 = 0 at h
      rw [h, mul_zero, zero_mul]⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    change (GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ * 1 *
      GroupScheme.GeneralLinear.diagonalMatrixUnits R t = 1
    group
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    change (GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ * (a.val.val * b.val.val) *
      GroupScheme.GeneralLinear.diagonalMatrixUnits R t =
      (GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ * a.val.val *
        GroupScheme.GeneralLinear.diagonalMatrixUnits R t *
      ((GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ * b.val.val *
        GroupScheme.GeneralLinear.diagonalMatrixUnits R t)
    group

theorem patternDiagonalConj_val (t : Fin r → Rˣ) (a : unitriangularPattern (R := R) P hP) :
    ((patternDiagonalConj P hP t a).val.val : GL (Fin r) R) =
      (GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ * a.val.val *
        GroupScheme.GeneralLinear.diagonalMatrixUnits R t := rfl

/-- In pattern coordinates, the diagonal conjugation multiplies the coordinate at `(i, j)` by
`t_i⁻¹ t_j`. -/
theorem unitriangularPatternEquiv_patternDiagonalConj [DecidableRel P] (t : Fin r → Rˣ)
    (X : UnitriangularPatternEntry P → R) :
    unitriangularPatternEquiv P hP
        (patternDiagonalConj P hP t ((unitriangularPatternEquiv P hP).symm X)) =
      fun ij => (((t ij.val.val.1)⁻¹ * t ij.val.val.2 : Rˣ) : R) * X ij := by
  funext ij
  have h := unitriangularPatternEquiv_symm_entry P hP X ij.val
  rw [show unitriangularPatternExtension P X ij.val = X ij by
    simp [unitriangularPatternExtension, ij.property]] at h
  change ((_ * _ * _ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) ij.val.val.1 ij.val.val.2 = _
  rw [diagonalMatrixUnits_inv_conj_apply]
  have h' : ((((unitriangularPatternEquiv P hP).symm X).val.val : GL (Fin r) R) :
      Matrix (Fin r) (Fin r) R) ij.val.val.1 ij.val.val.2 = X ij := h
  rw [h', Units.val_mul]
  ring

end DiagonalConj

section Adeles

variable {K : Type u} [Field K] [NumberField K]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

/-- **Haar scaling on the adeles.** Multiplication by an idele `c` scales every additive Haar
measure on `𝔸_K` by its idelic absolute value: the image of `μ` is `|c|⁻¹ μ`. -/
theorem map_idele_mul_left (μ : Measure (Adeles K)) [μ.IsAddHaarMeasure] (c : Ideles K) :
    μ.map (fun y => (c : Adeles K) * y) = (IdeleAbsoluteValue.full K c : ℝ≥0)⁻¹ • μ := by
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have h := addEquivAddHaarChar_smul_map μ (ContinuousAddEquiv.mulLeft c)
  rw [RankinSelbergGlobal.AdelicDiagonalUnipotentModulus.addEquivAddHaarChar_mulLeft_eq_full]
    at h
  have hc : (IdeleAbsoluteValue.full K c : ℝ≥0) ≠ 0 := (IdeleAbsoluteValue.full K c).ne_zero
  calc μ.map (fun y => (c : Adeles K) * y)
      = (IdeleAbsoluteValue.full K c : ℝ≥0)⁻¹ • ((IdeleAbsoluteValue.full K c : ℝ≥0) •
          μ.map (ContinuousAddEquiv.mulLeft c)) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        rfl
    _ = _ := by rw [h]

/-- **Haar scaling of a coordinate product.** For the product of copies of an additive Haar
measure on `𝔸_K` over a finite index type, multiplying the coordinates by ideles `c_i` changes
the integral by `∏_i |c_i|⁻¹`. -/
theorem integral_pi_idele_mul {ι : Type*} [Fintype ι] (μ : Measure (Adeles K)) [SigmaFinite μ]
    [μ.IsAddHaarMeasure] (c : ι → Ideles K) (F : (ι → Adeles K) → ℂ) :
    ∫ X, F (fun i => (c i : Adeles K) * X i) ∂(Measure.pi fun _ => μ) =
      ((∏ i, ((IdeleAbsoluteValue.full K (c i) : ℝ≥0) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ X, F X ∂(Measure.pi fun _ => μ) := by
  classical
  have hmap (i : ι) : μ.map (fun y => (c i : Adeles K) * y) =
      (IdeleAbsoluteValue.full K (c i) : ℝ≥0)⁻¹ • μ := map_idele_mul_left μ (c i)
  have hσ : ∀ i, SigmaFinite (μ.map (fun y => (c i : Adeles K) * y)) := fun i => by
    rw [hmap i]
    infer_instance
  let φ : (ι → Adeles K) ≃ₜ (ι → Adeles K) :=
    Homeomorph.piCongrRight fun i => (ContinuousAddEquiv.mulLeft (c i)).toHomeomorph
  have hφ : ⇑φ = fun X i => (c i : Adeles K) * X i := rfl
  have hpi : (Measure.pi fun _ => μ).map φ =
      (∏ i, (IdeleAbsoluteValue.full K (c i) : ℝ≥0)⁻¹) • Measure.pi fun _ => μ := by
    rw [hφ, Measure.pi_map_pi (μ := fun _ => μ)
      (f := fun i (y : Adeles K) => (c i : Adeles K) * y) (hμ := hσ)
      (fun i => ((continuous_const (y := (c i : Adeles K))).mul
        continuous_id).measurable.aemeasurable)]
    simp_rw [hmap]
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, ENNReal.ofNNReal_finsetProd,
      ← Finset.prod_mul_distrib]
    rfl
  calc ∫ X, F (fun i => (c i : Adeles K) * X i) ∂(Measure.pi fun _ => μ)
      = ∫ X, F X ∂((Measure.pi fun _ => μ).map φ) :=
        (φ.measurableEmbedding.integral_map F).symm
    _ = _ := by
        rw [hpi, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
        congr 2
        push_cast
        rfl

/-- **Conjugating the unipotent lift by a lift of a diagonal element.** Let the projection `p` have
central kernel killed by a positive integer `n`, and let `l` be a homomorphic lift of the adelic
upper unitriangular group. If `m` lies over the diagonal matrix `D = diag(t)`, then
`m⁻¹ l(a) m = l(D⁻¹ a D)` for every `a` in a transitive pattern subgroup: both sides are
homomorphisms of the pattern subgroup lying over the same map, and the pattern subgroup has
surjective `n`-th power map. -/
theorem lift_patternDiagonalConj {E : Type v} [Group E] {p : E →* AdelicGL K r} {n : ℕ}
    (hn : 0 < n) (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : ∀ x, p (l x) = x.val)
    (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    (t : Fin r → Ideles K) (m : E)
    (hm : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)
    (a : unitriangularPattern (R := Adeles K) P hP) :
    m⁻¹ * l a.val * m = l (patternDiagonalConj P hP t a).val := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : IsUnit (n : Adeles K) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnK).map (algebraMap K (Adeles K))
  let L₁ := (MulAut.conj m⁻¹).toMonoidHom.comp (l.comp (unitriangularPattern P hP).subtype)
  let L₂ := l.comp ((unitriangularPattern P hP).subtype.comp (patternDiagonalConj P hP t))
  have hproj (y : unitriangularPattern (R := Adeles K) P hP) : p (L₁ y) = p (L₂ y) := by
    change p (m⁻¹ * l y.val * m⁻¹⁻¹) = p (l (patternDiagonalConj P hP t y).val)
    rw [inv_inv, map_mul, map_mul, map_inv, hm, hl, hl]
    rfl
  have hlift : L₁ = L₂ := hom_eq_of_pow_surjective hcent hpow
    (pattern_pow_surjective P hP n he) _ _ hproj
  have h := DFunLike.congr_fun hlift a
  change m⁻¹ * l a.val * m⁻¹⁻¹ = _ at h
  rwa [inv_inv] at h

variable {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}
  {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- **The Borel intertwining integral under a diagonal element of the cover.** Let the projection
`p` have central kernel killed by a positive integer `n`, let `l` be a homomorphic lift of the
adelic upper unitriangular group compatible with the block lifts of `U`, and let `μ` be an additive
Haar measure on `𝔸_K`. Let `m` lie over the diagonal matrix `diag(t)` with idele entries, and
`σ = s(P_w)`. If `f(σ⁻¹ m σ e) = c f(e)` for every `e`, then
`I_w f (m g) = c ∏_{(i,j)} |t_i| / |t_j| · I_w f (g)`, the product over the coordinates `(i, j)`
of `N_w` (positions `i < j` with `w⁻¹ j < w⁻¹ i`). The factor is the Jacobian of the change of
variables `n ↦ m⁻¹ n m` on `N_w(𝔸_K)`. No integrability is assumed. -/
theorem borelIntertwiningIntegral_diagonal_mul {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (t : Fin r → Ideles K) (m : E)
    (hm : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t) (c : ℂ)
    (hf : ∀ e, f ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ * m *
      s (GroupScheme.GeneralLinear.permGL K w) * e) = c * f e) (g : E) :
    borelIntertwiningIntegral U μ w f (m * g) =
      c * ((∏ ij : UnitriangularPatternEntry (weylMinusPattern w⁻¹),
        ((IdeleAbsoluteValue.full K (t ij.val.val.1) : ℝ≥0) : ℝ) /
          ((IdeleAbsoluteValue.full K (t ij.val.val.2) : ℝ≥0) : ℝ) : ℝ) : ℂ) *
        borelIntertwiningIntegral U μ w f g := by
  let P := weylMinusPattern w⁻¹
  let hP := weylMinusTransitive w⁻¹
  let eP := unitriangularPatternEquiv (R := Adeles K) P hP
  let σ := s (GroupScheme.GeneralLinear.permGL K w)
  let cc : UnitriangularPatternEntry P → Ideles K := fun ij =>
    (t ij.val.val.1)⁻¹ * t ij.val.val.2
  let F : (UnitriangularPatternEntry P → Adeles K) → ℂ := fun X =>
    f (σ⁻¹ * l (eP.symm X).val * g)
  have hpt (X : UnitriangularPatternEntry P → Adeles K) :
      f (σ⁻¹ * l (eP.symm X).val * (m * g)) =
        c * F (fun ij => (cc ij : Adeles K) * X ij) := by
    have hconj := lift_patternDiagonalConj hn hcent hpow l (hl.proj_apply U) P hP t m hm
      (eP.symm X)
    have hX : patternDiagonalConj P hP t (eP.symm X) =
        eP.symm (fun ij => (cc ij : Adeles K) * X ij) := by
      apply eP.injective
      rw [eP.apply_symm_apply]
      exact unitriangularPatternEquiv_patternDiagonalConj P hP t X
    calc f (σ⁻¹ * l (eP.symm X).val * (m * g))
        = f (σ⁻¹ * m * σ * (σ⁻¹ * (m⁻¹ * l (eP.symm X).val * m) * g)) := by
          congr 1
          group
      _ = c * f (σ⁻¹ * (m⁻¹ * l (eP.symm X).val * m) * g) := hf _
      _ = c * F (fun ij => (cc ij : Adeles K) * X ij) := by
          rw [hconj, hX]
  have hprod : (∏ ij : UnitriangularPatternEntry P,
      ((IdeleAbsoluteValue.full K (cc ij) : ℝ≥0) : ℝ)⁻¹) =
      ∏ ij : UnitriangularPatternEntry P,
        ((IdeleAbsoluteValue.full K (t ij.val.val.1) : ℝ≥0) : ℝ) /
          ((IdeleAbsoluteValue.full K (t ij.val.val.2) : ℝ≥0) : ℝ) := by
    refine Finset.prod_congr rfl fun ij _ => ?_
    simp only [cc, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, NNReal.coe_mul,
      NNReal.coe_inv]
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  rw [borelIntertwiningIntegral_eq_pattern U l hl μ, borelIntertwiningIntegral_eq_pattern U l hl μ]
  change ∫ X, f (σ⁻¹ * l (eP.symm X).val * (m * g)) ∂(Measure.pi fun _ => μ) =
    _ * ∫ X, F X ∂(Measure.pi fun _ => μ)
  calc ∫ X, f (σ⁻¹ * l (eP.symm X).val * (m * g)) ∂(Measure.pi fun _ => μ)
      = ∫ X, c * F (fun ij => (cc ij : Adeles K) * X ij) ∂(Measure.pi fun _ => μ) := by
        congr 1
        funext X
        exact hpt X
    _ = c * ∫ X, F (fun ij => (cc ij : Adeles K) * X ij) ∂(Measure.pi fun _ => μ) :=
        integral_const_mul c _
    _ = c * ((((∏ ij : UnitriangularPatternEntry P,
          ((IdeleAbsoluteValue.full K (cc ij) : ℝ≥0) : ℝ)⁻¹ : ℝ) : ℂ)) *
          ∫ X, F X ∂(Measure.pi fun _ => μ)) := by
        rw [integral_pi_idele_mul μ cc F]
    _ = _ := by
        rw [hprod, mul_assoc]

end Adeles

end Langlands.Covering.GenuineAutomorphic
