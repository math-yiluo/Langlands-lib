import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviSliceSpan
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesKExtension
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Representation.Archimedean.UnitaryCompactAdmissibility

/-!
# The Levi product transform maps the Borel induction onto the block induction

Let `T_i` be distribution transforms mapping the `K_i`-finite principal series of characters
`χ_{i,0}, …, χ_{i,N_i-1}` of the blocks `i` of a shape `B` onto the `K_i`-finite functions of
blocks `π_i`. For a `K`-finite function `f` of `I(π, s)`, interpolation on finite grids of the
blocks and an average over `K_M = ∏_i K_{N_i}` produce a continuous `K`-finite function on `K`
with the covariance of the Borel induction of the characters `χ_{i,a} |·|^{s_i}`. Its extension
`f'` to `GL_N(F)` lies in the Borel induction, and the Levi product transform of `f'` is `f`.
See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Characters of the coordinates -/

/-- The half-modulus exponent of the coordinate `p` of the Borel subgroup is `(N - 1)/2 - p`. -/
theorem blockHalfExponent_singletons (p : Fin N) :
    blockHalfExponent (singletons N).size p = ((N : ℝ) - 1) / 2 - (p : ℕ) := by
  rw [blockHalfExponent_eq_rank, start_singletons]
  have h1 : (∑ j, (singletons N).size j) = N := by simp
  rw [h1, singletons_size]
  push_cast
  ring

variable (B) in
/-- The characters `χ''_l = χ_{i,a} |·|_F^{s_i}` of the coordinates `l = (i, a)` of the blocks
of `B` (and `1` for `l ≥ N`). -/
def twistedCoordinateCharacter (χ : Fin B.length → ℕ → Fˣ → ℂ) (s : Fin B.length → ℂ)
    (l : ℕ) (x : Fˣ) : ℂ :=
  if h : l < N then
    χ (B.indexEquiv.symm ⟨l, h⟩).1 (B.indexEquiv.symm ⟨l, h⟩).2 x *
      ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s (B.indexEquiv.symm ⟨l, h⟩).1
  else 1

theorem twistedCoordinateCharacter_index (χ : Fin B.length → ℕ → Fˣ → ℂ) (s : Fin B.length → ℂ)
    (j : Fin B.length) (c : Fin (B.size j)) (x : Fˣ) :
    twistedCoordinateCharacter B χ s ((B.index j c : Fin N) : ℕ) x =
      χ j c x * ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ s j := by
  unfold twistedCoordinateCharacter
  simp only [(B.index j c).isLt, ↓reduceDIte, Fin.eta]
  rw [show B.index j c = B.indexEquiv ⟨j, c⟩ from rfl, Equiv.symm_apply_apply]

/-- The power `x ↦ (|x|_F)^z` is continuous on `Fˣ`. -/
theorem continuous_normPow_cpow (z : ℂ) :
    Continuous fun x : Fˣ => ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ z := by
  refine Continuous.cpow ?_ continuous_const fun x => ?_
  · exact Complex.continuous_ofReal.comp ((continuous_norm.comp Units.continuous_val).pow _)
  · exact Complex.ofReal_mem_slitPlane.mpr (pow_pos (norm_pos_iff.mpr x.ne_zero) _)

theorem normPow_cpow_mul (z : ℂ) (x y : Fˣ) :
    ((‖((x * y : Fˣ) : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ z =
      ((‖(x : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ z *
        ((‖(y : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^ z := by
  rw [Units.val_mul, norm_mul, mul_pow, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity) z

/-- The characters `χ''_l` are continuous, unital and multiplicative. -/
theorem twistedCoordinateCharacter_spec {χ : Fin B.length → ℕ → Fˣ → ℂ}
    (hχ : ∀ i a, Continuous (χ i a) ∧ χ i a 1 = 1 ∧ ∀ x y, χ i a (x * y) = χ i a x * χ i a y)
    (s : Fin B.length → ℂ) (l : ℕ) :
    Continuous (twistedCoordinateCharacter B χ s l) ∧ twistedCoordinateCharacter B χ s l 1 = 1 ∧
      ∀ x y, twistedCoordinateCharacter B χ s l (x * y) =
        twistedCoordinateCharacter B χ s l x * twistedCoordinateCharacter B χ s l y := by
  unfold twistedCoordinateCharacter
  split_ifs with h
  · refine ⟨(hχ _ _).1.mul (continuous_normPow_cpow _), ?_, fun x y => ?_⟩
    · simp [(hχ _ _).2.1]
    · rw [(hχ _ _).2.2, normPow_cpow_mul]
      ring
  · exact ⟨continuous_const, rfl, fun _ _ => by ring⟩

/-- The inducing character of `B` is trivial on diagonal blocks with entries of absolute value
one. -/
theorem inducingCharacter_diagonal_eq_one (s : Fin B.length → ℂ)
    (e : ∀ j, Fin (B.size j) → Fˣ) (he : ∀ j c, ‖(e j c : F)‖ = 1) :
    inducingCharacter B s
      (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) = 1 := by
  unfold inducingCharacter
  refine Finset.prod_eq_one fun j _ => ?_
  rw [normalizedDeterminantAbs_diagonalUnits]
  simp [he]

/-- The principal-series character of the coordinate characters `χ''` at the diagonal of
`(e_j)_j` is the inducing character of `B` times the principal-series characters of the
blocks. -/
theorem principalSeriesCharacter_twisted (χ : Fin B.length → ℕ → Fˣ → ℂ) (s : Fin B.length → ℂ)
    (e : ∀ j, Fin (B.size j) → Fˣ) :
    principalSeriesCharacter F N (twistedCoordinateCharacter B χ s)
        (fun p => e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2) =
      inducingCharacter B s
          (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) *
        ∏ j, principalSeriesCharacter F (B.size j) (χ j) (e j) := by
  classical
  have h1 : inducingCharacter B s
      (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) =
      ∏ j, ∏ c, ((‖(e j c : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ^
        (s j + (blockHalfExponent B.size j : ℂ)) := by
    unfold inducingCharacter
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [normalizedDeterminantAbs_diagonalUnits, ofReal_prod_cpow _ _ (fun c => by positivity)]
  rw [h1]
  simp only [principalSeriesCharacter]
  rw [← Finset.prod_mul_distrib]
  simp only [← Finset.prod_mul_distrib]
  rw [← (B.indexEquiv).prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  rw [Equiv.symm_apply_apply]
  rw [show B.indexEquiv ⟨j, c⟩ = B.index j c from rfl, twistedCoordinateCharacter_index]
  have hx : ((‖(e j c : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (e j c).ne_zero))
  have hexp : ((N : ℂ) - 1) / 2 - (((B.index j c : Fin N) : ℕ) : ℂ) =
      (blockHalfExponent B.size j : ℂ) + (((B.size j : ℂ) - 1) / 2 - ((c : ℕ) : ℂ)) := by
    have h := (blockHalfExponent_singletons (B.index j c)).symm.trans
      (blockHalfExponent_singletons_index j c)
    have h' := congrArg (fun r : ℝ => (r : ℂ)) h
    push_cast at h'
    exact h'
  rw [hexp, Complex.cpow_add _ _ hx, Complex.cpow_add _ _ hx]
  ring

variable {πt : Blocks F (singletons N)}
  (χt : ∀ p : Fin (singletons N).length, Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
  (χ : Fin B.length → ℕ → Fˣ → ℂ)

/-- The character of the Borel induction of the characters `χt` with the parameter
`s̃ = s ∘ coordinateBlock` at a diagonal element is the principal-series character of the
coordinate characters `χ''`. -/
theorem characterInducingMultiplier_singletonLevi_twisted
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (s : Fin B.length → ℂ) (a : Fin N → Fˣ) :
    characterInducingMultiplier χt (fun p => s (B.coordinateBlock p)) (singletonLevi F a) =
      principalSeriesCharacter F N (twistedCoordinateCharacter B χ s) a := by
  classical
  rw [characterInducingMultiplier_singletonLevi, principalSeriesCharacter]
  rw [← (B.indexEquiv).prod_comp, ← (B.indexEquiv).prod_comp, Fintype.prod_sigma,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  rw [show B.indexEquiv ⟨j, c⟩ = B.index j c from rfl, twistedCoordinateCharacter_index]
  have hcb : B.coordinateBlock (B.index j c) = j := by
    simp [BlockShape.coordinateBlock, show B.index j c = B.indexEquiv ⟨j, c⟩ from rfl]
  have hx : ((‖(a (B.index j c) : F)‖ ^ Module.finrank ℝ F : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (a _).ne_zero))
  simp only [singletonCoordinateWeight, hcb, hχχ, normalizedAbsUnits_apply]
  rw [blockHalfExponent_singletons]
  have he : (((((N : ℝ) - 1) / 2 - ((B.index j c : Fin N) : ℕ) : ℝ)) : ℂ) =
      ((N : ℂ) - 1) / 2 - (((B.index j c : Fin N) : ℕ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.cpow_add _ _ hx]
  ring

/-! ### Diagonal unitary elements -/

/-- The diagonal entries of a diagonal unitary matrix have absolute value one. -/
theorem norm_eq_one_of_diagonal_mem_unitaryGroup {n : ℕ} (a : Fin n → Fˣ)
    (t : Matrix.unitaryGroup (Fin n) F)
    (ht : (t : Matrix (Fin n) (Fin n) F) = Matrix.diagonal fun i => (a i : F)) (l : Fin n) :
    ‖(a l : F)‖ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp t.2
  rw [ht, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at h
  have hl := congrFun (congrFun h l) l
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def,
    RCLike.mul_conj] at hl
  have h2 : ‖(a l : F)‖ ^ 2 = 1 := by exact_mod_cast hl
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- A diagonal matrix with entries of absolute value one is unitary. -/
theorem diagonalUnits_mem_unitaryCompact {n : ℕ} (e : Fin n → Fˣ) (he : ∀ c, ‖(e c : F)‖ = 1) :
    (Iwasawa.diagonalUnits e : Langlands.GeneralLinear n F) ∈ unitaryCompact F n := by
  change ((Iwasawa.diagonalUnits e : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ∈
    Matrix.unitaryGroup (Fin n) F
  rw [Iwasawa.diagonalUnits_val, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext c
  simp only [Pi.star_apply, RCLike.star_def, RCLike.mul_conj, he]
  simp

/-! ### The grid average of the slices -/

section Average

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]
  (S : ∀ i : Fin B.length, Finset (Langlands.GeneralLinear (B.size i) F))
  (et : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →
    Langlands.GeneralLinear (B.size i) F → ℂ)
  (μK : Measure (∀ i : Fin B.length, unitaryCompact F (B.size i)))

/-- The grid average at `1` of the slice of a continuous function at `κ ∈ K` is continuous in
`κ`. -/
theorem continuous_gridAverage_slice [IsFiniteMeasure μK] (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ} (hfc : Continuous f)
    (hetc : ∀ i x, Continuous (et i x)) :
    Continuous fun κ : unitaryCompact F N =>
      gridAverage S et μK (slice B s f (κ : Langlands.GeneralLinear N F)) 1 := by
  have := fun n => compactSpace_unitaryCompact (F := F) n
  have := fun n => secondCountableTopology_unitaryCompact (F := F) n
  have hrew : (Function.uncurry fun (κ : unitaryCompact F N)
      (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) =>
        gridIntegrand S et (slice B s f (κ : Langlands.GeneralLinear N F)) 1 k) =
      fun x => ∑ p ∈ Fintype.piFinset S, ((inducingCharacter B s p)⁻¹ *
        f (B.leviEmbedding F (p * (compactLeviPoint B x.2)⁻¹) *
          (x.1 : Langlands.GeneralLinear N F))) *
        ∏ i, et i (p i) ((1 : B.Levi F) i * (x.2 i : Langlands.GeneralLinear (B.size i) F)) := by
    funext x
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [slice]
    rw [PrincipalSeries.inducingCharacter_mul_unitary s p (compactLeviPoint B x.2)⁻¹
      (fun i => inv_mem (x.2 i).2)]
  have hcont : Continuous (Function.uncurry fun (κ : unitaryCompact F N)
      (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) =>
        gridIntegrand S et (slice B s f (κ : Langlands.GeneralLinear N F)) 1 k) := by
    rw [hrew]
    refine continuous_finsetSum _ fun p _ => ?_
    refine (continuous_const.mul (hfc.comp ?_)).mul
      (continuous_finsetProd _ fun i _ => (hetc i (p i)).comp ?_)
    · exact ((B.leviEmbeddingContinuous F).continuous.comp (continuous_const.mul
        (continuous_compactLeviPoint.comp continuous_snd).inv)).mul
        (continuous_subtype_val.comp continuous_fst)
    · exact continuous_const.mul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := μK) hcont isCompact_univ
  simpa only [Measure.restrict_univ, gridAverage] using h

/-- For `f ∈ I(π, s)_K` the right translates of `κ ↦ gridAverage (slice f κ) 1` on `K` span a
finite-dimensional space. -/
theorem finiteDimensional_gridAverage_slice [IsFiniteMeasure μK]
    (hetc : ∀ i x, Continuous (et i x)) {π : Blocks F B} {s : Fin B.length → ℂ}
    {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ inducedKFinite π s) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin N) F =>
      fun x : Matrix.unitaryGroup (Fin N) F =>
        gridAverage S et μK (slice B s f (Unitary.toUnits (x * k))) 1)) := by
  have hadd : ∀ (h₁ h₂ : covariantFunctions π s) (g : Langlands.GeneralLinear N F),
      slice B s ((h₁ + h₂ : covariantFunctions π s) : Langlands.GeneralLinear N F → ℂ) g =
        slice B s (h₁ : Langlands.GeneralLinear N F → ℂ) g +
          slice B s (h₂ : Langlands.GeneralLinear N F → ℂ) g := by
    intro h₁ h₂ g
    funext m
    simp [slice, mul_add]
  have hsmul : ∀ (a : ℂ) (h : covariantFunctions π s) (g : Langlands.GeneralLinear N F),
      slice B s ((a • h : covariantFunctions π s) : Langlands.GeneralLinear N F → ℂ) g =
        a • slice B s (h : Langlands.GeneralLinear N F → ℂ) g := by
    intro a h g
    funext m
    simp only [slice, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hint : ∀ (h : covariantFunctions π s) (g : Langlands.GeneralLinear N F),
      Integrable (gridIntegrand S et (slice B s (h : Langlands.GeneralLinear N F → ℂ) g) 1) μK :=
    fun h g => integrable_gridIntegrand S et μK (continuous_of_mem_leviProduct (h.2.2 g)) hetc 1
  let Λ : covariantFunctions π s →ₗ[ℂ] (Matrix.unitaryGroup (Fin N) F → ℂ) :=
    { toFun := fun h x => gridAverage S et μK
        (slice B s (h : Langlands.GeneralLinear N F → ℂ) (Unitary.toUnits x)) 1
      map_add' := fun h₁ h₂ => by
        funext x
        rw [Pi.add_apply, hadd]
        exact gridAverage_add S et μK 1 (hint h₁ _) (hint h₂ _)
      map_smul' := fun a h => by
        funext x
        rw [hsmul]
        exact gridAverage_smul S et μK a _ 1 }
  let V := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) f)
  have : FiniteDimensional ℂ V := hf.2
  have hVcov : V ≤ covariantFunctions π s := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact (rightTranslation_mem_inducedSpace hf.1 _).2 []
  let V' := V.comap (covariantFunctions π s).subtype
  have : FiniteDimensional ℂ V' :=
    LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hVcov).symm
  refine Submodule.finiteDimensional_of_le (S₂ := V'.map Λ) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (Unitary.toUnits k) f,
    hVcov (Submodule.subset_span ⟨matrixUnitaryToCompact F N k, rfl⟩)⟩,
    Submodule.subset_span ⟨matrixUnitaryToCompact F N k, rfl⟩, ?_⟩
  funext x
  change gridAverage S et μK (slice B s (Whittaker.rightTranslation ℂ
      (Langlands.GeneralLinear N F) (Unitary.toUnits k) f) (Unitary.toUnits x)) 1 =
    gridAverage S et μK (slice B s f (Unitary.toUnits (x * k))) 1
  congr 1
  funext m
  change (inducingCharacter B s m)⁻¹ *
      f (B.leviEmbedding F m * Unitary.toUnits x * Unitary.toUnits k) =
    (inducingCharacter B s m)⁻¹ * f (B.leviEmbedding F m * Unitary.toUnits (x * k))
  rw [map_mul, mul_assoc]

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
/-- Left multiplication of the argument of the slices by a diagonal unitary element of the Levi
multiplies the grid average at `1` by the principal-series characters of the blocks. -/
theorem gridAverage_slice_diagonal_mul
    [MeasurableMul (∀ i : Fin B.length, unitaryCompact F (B.size i))]
    [μK.IsMulLeftInvariant] (χ : Fin B.length → ℕ → Fˣ → ℂ)
    (het : ∀ i x, et i x ∈ principalSeries F (B.size i) (χ i)) (s : Fin B.length → ℂ)
    (f : Langlands.GeneralLinear N F → ℂ) (e : ∀ j, Fin (B.size j) → Fˣ)
    (he : ∀ j c, ‖(e j c : F)‖ = 1) (g : Langlands.GeneralLinear N F) :
    gridAverage S et μK (slice B s f (B.leviEmbedding F
        (fun j => (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F)) * g)) 1 =
      (∏ j, principalSeriesCharacter F (B.size j) (χ j) (e j)) *
        gridAverage S et μK (slice B s f g) 1 := by
  let k₀ : ∀ j : Fin B.length, unitaryCompact F (B.size j) :=
    fun j => ⟨Iwasawa.diagonalUnits (e j), diagonalUnits_mem_unitaryCompact (e j) (he j)⟩
  have h1 : slice B s f (B.leviEmbedding F (compactLeviPoint B k₀) * g) =
      fun x => slice B s f g (x * compactLeviPoint B k₀) := by
    funext x
    exact (PrincipalSeries.slice_mul_unitary s f g x _ fun j => (k₀ j).2).symm
  have h2 : (1 : B.Levi F) * compactLeviPoint B k₀ = fun j =>
      (Iwasawa.diagonalUnits (e j) : Langlands.GeneralLinear (B.size j) F) *
        ((1 : upperUnipotent (B.size j) F) : Langlands.GeneralLinear (B.size j) F) *
          (1 : B.Levi F) j := by
    funext j
    simp [compactLeviPoint, k₀]
  change gridAverage S et μK (slice B s f (B.leviEmbedding F (compactLeviPoint B k₀) * g)) 1 = _
  rw [h1, gridAverage_mul_compact, h2, gridAverage_diagonal_unipotent_mul S et μK χ het]

omit [∀ n : ℕ, BorelSpace (unitaryCompact F n)] in
/-- If `f''` is in the Borel induction and agrees on `K` with `κ ↦ gridAverage (slice f κ) 1`,
its slices at the points of `K` are the grid averages of the slices of `f`. -/
theorem slice_eq_gridAverage [MeasurableMul (∀ i : Fin B.length, unitaryCompact F (B.size i))]
    [μK.IsMulLeftInvariant] {πt : Blocks F (singletons N)}
    (χt : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
    (χ : Fin B.length → ℕ → Fˣ → ℂ)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x)
    (het : ∀ i x, et i x ∈ principalSeries F (B.size i) (χ i)) (s : Fin B.length → ℂ)
    (f : Langlands.GeneralLinear N F → ℂ) {f'' : Langlands.GeneralLinear N F → ℂ}
    (hf'' : f'' ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)))
    (hval : ∀ κ ∈ unitaryCompact F N, f'' κ = gridAverage S et μK (slice B s f κ) 1)
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N) (m : B.Levi F) :
    slice B s f'' κ m = gridAverage S et μK (slice B s f κ) m := by
  choose a u k hk hm using fun i =>
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact (m i)
  let k' : ∀ i : Fin B.length, unitaryCompact F (B.size i) := fun i => ⟨k i, hk i⟩
  have hcomp : slice B s f'' κ (compactLeviPoint B k') =
      gridAverage S et μK (slice B s f κ) (compactLeviPoint B k') := by
    have hκ' : B.leviEmbedding F (compactLeviPoint B k') * κ ∈ unitaryCompact F N :=
      mul_mem (PrincipalSeries.leviEmbedding_mem_unitaryCompact _ fun i => (k' i).2) hκ
    have h1 : slice B s f'' κ (compactLeviPoint B k') =
        f'' (B.leviEmbedding F (compactLeviPoint B k') * κ) := by
      rw [← one_mul (compactLeviPoint B k'), PrincipalSeries.slice_mul_unitary s f'' κ 1
        (compactLeviPoint B k') fun i => (k' i).2]
      simp [slice, PrincipalSeries.inducingCharacter_one]
    have h2 : slice B s f (B.leviEmbedding F (compactLeviPoint B k') * κ) =
        fun x => slice B s f κ (x * compactLeviPoint B k') := by
      funext x
      exact (PrincipalSeries.slice_mul_unitary s f κ x _ fun i => (k' i).2).symm
    rw [h1, hval _ hκ', h2, gridAverage_mul_compact, one_mul]
  have hm1 : m = (fun i => (Iwasawa.diagonalUnits (a i) : Langlands.GeneralLinear (B.size i) F)) *
      (fun i => (u i : Langlands.GeneralLinear (B.size i) F)) * compactLeviPoint B k' :=
    funext fun i => hm i
  have hm2 : m = fun i => (Iwasawa.diagonalUnits (a i) : Langlands.GeneralLinear (B.size i) F) *
      (u i : Langlands.GeneralLinear (B.size i) F) * compactLeviPoint B k' i :=
    funext fun i => hm i
  have hL : slice B s f'' κ m = (∏ j, principalSeriesCharacter F (B.size j) (χ j) (a j)) *
      slice B s f'' κ (compactLeviPoint B k') := by
    rw [hm1, slice_diagonal_unipotent_mul χt hχt s hf'' κ a (fun i => (u i).2),
      characterInducingMultiplier_singletonLevi_twisted χt χ hχχ, principalSeriesCharacter_twisted,
      ← mul_assoc, inv_mul_cancel₀ (PrincipalSeries.inducingCharacter_ne_zero s _), one_mul]
  have hR : gridAverage S et μK (slice B s f κ) m =
      (∏ j, principalSeriesCharacter F (B.size j) (χ j) (a j)) *
        gridAverage S et μK (slice B s f κ) (compactLeviPoint B k') := by
    rw [hm2]
    exact gridAverage_diagonal_unipotent_mul S et μK χ het _ a u _
  rw [hL, hR, hcomp]

end Average

/-! ### The Levi product transform on slices -/

section Transform

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]
  {r : Fin B.length → ℕ}
  (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
  (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))

/-- If the slice at `κ ∈ K` of a smooth function is a finite sum of products of smooth functions
of the blocks, the slice of its Levi product transform is the sum of the products of the block
transforms. -/
theorem slice_leviDistributionTransform_eq (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (hν : ∀ i j, IsFiniteMeasure (ν i j)) (s : Fin B.length → ℂ)
    {h : Langlands.GeneralLinear N F → ℂ} (hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h)
    {κ : Langlands.GeneralLinear N F} (hκ : κ ∈ unitaryCompact F N)
    {T : Type*} [Fintype T] (a : T → ℂ) (w : T → ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ)
    (hw : ∀ t i, ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (w t i))
    (hsum : ∀ m, slice B s h κ m = ∑ t, a t * ∏ i, w t i (m i)) (m : B.Levi F) :
    slice B s (leviDistributionTransform B D c ν h) κ m =
      ∑ t, a t * ∏ i, distributionTransform F (D i) (c i) (ν i) (w t i) (m i) := by
  let h' := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) κ
    ((blockFlatWeight F B).flat (sliceExponent B s) h)
  have hh' : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h' :=
    ((blockFlatWeight F B).smooth_flat (sliceExponent B s) hh).comp contMDiff_mul_right
  have hprod : ∀ m : B.Levi F, h' (B.leviEmbedding F m) = ∑ t, a t * ∏ i, w t i (m i) := by
    intro m
    rw [← hsum m, slice_eq_flat s h hκ m]
    rfl
  have hQ := leviDistributionTransform_leviEmbedding B D c ν hν hh' w hw a hprod
  have hQh : leviDistributionTransform B D c ν h' =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) κ
        ((blockFlatWeight F B).flat (sliceExponent B s) (leviDistributionTransform B D c ν h)) := by
    rw [leviDistributionTransform_rightTranslation,
      leviDistributionTransform_flat B D c ν hD _ _ hh]
  rw [slice_eq_flat s _ hκ m, ← hQ m, hQh]
  rfl

end Transform

end Langlands.NormalizedIntertwining.Archimedean
