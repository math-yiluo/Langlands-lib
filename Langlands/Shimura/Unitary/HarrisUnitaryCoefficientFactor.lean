import Langlands.Shimura.Unitary.HarrisUnitaryFactorTensorCohomology
import Langlands.Shimura.Unitary.HarrisUnitaryCompactIntertwiner
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Langlands.Representation.Clifford.TensorFactor
import Langlands.Representation.IrreducibleTensorEvaluation

/-!
# The factor at the distinguished place of a coefficient system of the Harris unitary group

See `HarrisUnitaryCoefficientFactor.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open NormedSpace Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Covariance of a differential of the unitary group -/

section Covariance

section RealFormSpan

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

/-- The real form of `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` spans it over `ℂ`. -/
theorem span_harrisUnitaryRealForm_eq_top :
    Submodule.span ℂ (harrisUnitaryRealForm n I d) = ⊤ := by
  refine eq_top_iff.mpr fun X _ => ?_
  have hmem (Y : HarrisUnitaryLieModel n I d) :
      harrisUnitaryLieModelInclusion n I d Y ∈ harrisUnitaryRealForm n I d := by
    change (Y : I → Matrix (Fin n) (Fin n) ℂ) +
      harrisArchimedeanInvolution n I d (Y : I → Matrix (Fin n) (Fin n) ℂ) = 0
    rw [mem_harrisUnitaryLieModel_iff.mp Y.property, add_neg_cancel]
  rw [← (harrisUnitaryLieRealForm n I d).incl_re_add_I_smul_incl_im X]
  exact Submodule.add_mem _ (Submodule.subset_span (hmem _))
    (Submodule.smul_mem _ _ (Submodule.subset_span (hmem _)))

end RealFormSpan

section MatrixConjugation

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

/-- Conjugation by an element of the unitary group preserves the real form. -/
theorem harrisUnitaryAd_mem_realForm (g : (harrisArchimedeanInvolution n I d).unitary)
    {X : HarrisUnitaryLieAlgebra n I} (hX : X ∈ harrisUnitaryRealForm n I d) :
    harrisUnitaryAd n I d g X ∈ harrisUnitaryRealForm n I d := by
  let σ := harrisArchimedeanInvolution n I d
  let u : (I → Matrix (Fin n) (Fin n) ℂ)ˣ := g
  have hu : (u : I → Matrix (Fin n) (Fin n) ℂ) * σ (u : I → Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (AlgebraInvolution.mem_unitary_iff _ _).mp g.2
  have hσu : σ (u : I → Matrix (Fin n) (Fin n) ℂ) =
      ((u⁻¹ : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) := by
    rw [← one_mul (σ (u : I → Matrix (Fin n) (Fin n) ℂ)), ← Units.inv_mul u, mul_assoc, hu,
      mul_one]
  have hσu' : σ ((u⁻¹ : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) =
      (u : I → Matrix (Fin n) (Fin n) ℂ) := by
    rw [← hσu, AlgebraInvolution.apply_apply]
  have hx : X.matrices + σ X.matrices = 0 := hX
  change (harrisUnitaryAd n I d g X).matrices + σ (harrisUnitaryAd n I d g X).matrices = 0
  rw [matrices_harrisUnitaryAd]
  change (u : I → Matrix (Fin n) (Fin n) ℂ) * X.matrices *
      ((u⁻¹ : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) +
    σ ((u : I → Matrix (Fin n) (Fin n) ℂ) * X.matrices *
      ((u⁻¹ : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ)) = 0
  rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul, hσu, hσu',
    mul_assoc (u : I → Matrix (Fin n) (Fin n) ℂ) X.matrices, ← mul_add, ← add_mul, hx, zero_mul,
    mul_zero]

/-- The one-parameter subgroup of a conjugated real-form element is the conjugated one-parameter
subgroup. -/
theorem harrisUnitaryExpCurve_ad (g : (harrisArchimedeanInvolution n I d).unitary)
    {X : HarrisUnitaryLieAlgebra n I} (hX : X ∈ harrisUnitaryRealForm n I d) (t : ℝ) :
    harrisUnitaryExpCurve (harrisUnitaryAd n I d g X) (harrisUnitaryAd_mem_realForm g hX) t =
      g * harrisUnitaryExpCurve X hX t * g⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  funext j
  let u : (I → Matrix (Fin n) (Fin n) ℂ)ˣ := g
  let uj : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    Units.map (Pi.evalMonoidHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) j) u
  change exp (t • (harrisUnitaryAd n I d g X).matrices j) =
    (uj : Matrix (Fin n) (Fin n) ℂ) * exp (t • X.matrices j) *
      ((uj⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
  rw [matrices_harrisUnitaryAd, ← Matrix.exp_units_conj uj (t • X.matrices j)]
  congr 1
  change t • ((uj : Matrix (Fin n) (Fin n) ℂ) * X.matrices j *
    ((uj⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) = _
  rw [Matrix.mul_smul, Matrix.smul_mul]

end MatrixConjugation

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

/-- **Covariance.** If `ξ` is the differential of a representation `ξK` of the unitary group,
then `ξK(g) ξ(X) = ξ(Ad(g) X) ξK(g)` for every `g` in the unitary group. -/
theorem harrisUnitaryDifferential_covariance {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
    {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (g : (harrisArchimedeanInvolution n I d).unitary)
    (X : HarrisUnitaryLieAlgebra n I) (w : W) :
    ξK g (ξ X w) = ξ (harrisUnitaryAd n I d g X) (ξK g w) := by
  let f := (ξK g).comp ((LinearMap.applyₗ (R := ℂ) w).comp ξ.toLinearMap)
  let f' := (LinearMap.applyₗ (R := ℂ) (ξK g w)).comp
    (ξ.toLinearMap.comp (harrisUnitaryAd n I d g))
  have he : f = f' := by
    apply LinearMap.ext_on (span_harrisUnitaryRealForm_eq_top (n := n) (I := I) (d := d))
    intro Y hY
    change ξK g (ξ Y w) = ξ (harrisUnitaryAd n I d g Y) (ξK g w)
    by_contra h
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr h)
    have hder := hξ _ _ (isHarrisUnitaryTangent_expCurve Y hY) w (ℓ.comp (ξK g))
    have hder' := hξ _ _ (isHarrisUnitaryTangent_expCurve _ (harrisUnitaryAd_mem_realForm g hY))
      (ξK g w) ℓ
    have hcancel : ξK g⁻¹ (ξK g w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    have hf : (fun t => ℓ (ξK (harrisUnitaryExpCurve (harrisUnitaryAd n I d g Y)
        (harrisUnitaryAd_mem_realForm g hY) t) (ξK g w))) =
        fun t => (ℓ.comp (ξK g)) (ξK (harrisUnitaryExpCurve Y hY t) w) := by
      funext t
      rw [harrisUnitaryExpCurve_ad g hY t]
      simp only [map_mul, Module.End.mul_apply, hcancel, LinearMap.comp_apply]
    rw [hf] at hder'
    have hvalue : ℓ (ξK g (ξ Y w)) = ℓ (ξ (harrisUnitaryAd n I d g Y) (ξK g w)) :=
      hder.unique hder'
    exact hℓ (by rw [map_sub, hvalue, sub_self])
  exact LinearMap.congr_fun he X

end Covariance

/-! ## The compact factors and their Lie algebra -/

section Complement

variable (n : ℕ) {I : Type} [Fintype I] [DecidableEq I] (d : I)

/-- The elements of the unitary group of `harrisArchimedeanInvolution n I d` with component `1`
at `d`: the product of the compact factors `U(n)` at the indices `i ≠ d`. -/
def harrisFactorComplement (n : ℕ) {I : Type*} [DecidableEq I] (d : I) :
    Subgroup (harrisArchimedeanInvolution n I d).unitary :=
  (harrisFactorProjection n d).ker

variable {n d}

omit [Fintype I] in
theorem mem_harrisFactorComplement_iff {g : (harrisArchimedeanInvolution n I d).unitary} :
    g ∈ harrisFactorComplement n d ↔
      ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) d = 1 := by
  rw [harrisFactorComplement, MonoidHom.mem_ker]
  constructor
  · intro h
    exact congrArg (fun x : (harrisArchimedeanInvolution n Unit ()).unitary =>
      ((x : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ) : Unit → Matrix (Fin n) (Fin n) ℂ) ()) h
  · intro h
    apply Subtype.ext
    apply Units.ext
    funext u
    exact h

omit [Fintype I] in
/-- The factor at `d` commutes with the compact factors. -/
theorem harrisFactorInclusion_commute (h : (harrisArchimedeanInvolution n Unit ()).unitary)
    {c : (harrisArchimedeanInvolution n I d).unitary} (hc : c ∈ harrisFactorComplement n d) :
    harrisFactorInclusion n d h * c = c * harrisFactorInclusion n d h := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change (Pi.mulSingle d (((h : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Unit → Matrix (Fin n) (Fin n) ℂ) ()) : I → Matrix (Fin n) (Fin n) ℂ) i *
      ((c : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) i =
    ((c : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) i *
      (Pi.mulSingle d (((h : (Unit → Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Unit → Matrix (Fin n) (Fin n) ℂ) ()) : I → Matrix (Fin n) (Fin n) ℂ) i
  by_cases hi : i = d
  · subst hi
    rw [mem_harrisFactorComplement_iff.mp hc, one_mul, mul_one]
  · rw [Pi.mulSingle_eq_of_ne hi, one_mul, mul_one]

omit [Fintype I] in
/-- The compact factors fix the Lie algebra of the factor at `d` under the adjoint action. -/
theorem harrisUnitaryAd_lieInclusion_of_mem_complement
    {c : (harrisArchimedeanInvolution n I d).unitary} (hc : c ∈ harrisFactorComplement n d)
    (X : HarrisUnitaryLieAlgebra n Unit) :
    harrisUnitaryAd n I d c (harrisFactorLieInclusion n d X) = harrisFactorLieInclusion n d X := by
  apply HarrisUnitaryLieAlgebra.ext
  rw [matrices_harrisUnitaryAd]
  funext i
  rw [Pi.mul_apply, Pi.mul_apply, harrisFactorLieInclusion_matrices]
  by_cases hi : i = d
  · subst hi
    have hinv := mem_harrisFactorComplement_iff.mp (inv_mem hc)
    rw [Pi.single_eq_same, mem_harrisFactorComplement_iff.mp hc, hinv, one_mul, mul_one]
  · rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]

omit [Fintype I] in
/-- The one-parameter subgroup of a real-form element with component `0` at `d` lies in the
compact factors. -/
theorem harrisUnitaryExpCurve_mem_complement {Y : HarrisUnitaryLieAlgebra n I}
    (hY : Y ∈ harrisUnitaryRealForm n I d) (hd : harrisFactorLieProjection n d Y = 0) (t : ℝ) :
    harrisUnitaryExpCurve Y hY t ∈ harrisFactorComplement n d := by
  rw [mem_harrisFactorComplement_iff]
  have h0 : Y.matrices d = 0 :=
    congrArg (fun X : HarrisUnitaryLieAlgebra n Unit => X.matrices ()) hd
  change exp (t • Y.matrices d) = 1
  rw [h0, smul_zero, exp_zero]

/-- An element with component `0` at `d` is a combination `Y₁ + i Y₂` of real-form elements with
component `0` at `d`. -/
theorem harrisFactorComplementLie_induction {p : HarrisUnitaryLieAlgebra n I → Prop}
    (hreal : ∀ Y ∈ harrisUnitaryRealForm n I d, harrisFactorLieProjection n d Y = 0 → p Y)
    (hadd : ∀ Y Z, p Y → p Z → p (Y + Z)) (hsmul : ∀ (c : ℂ) Y, p Y → p (c • Y))
    {Y : HarrisUnitaryLieAlgebra n I} (hY : harrisFactorLieProjection n d Y = 0) : p Y := by
  have hmem (Z : HarrisUnitaryLieModel n I d) :
      harrisUnitaryLieModelInclusion n I d Z ∈ harrisUnitaryRealForm n I d := by
    change (Z : I → Matrix (Fin n) (Fin n) ℂ) +
      harrisArchimedeanInvolution n I d (Z : I → Matrix (Fin n) (Fin n) ℂ) = 0
    rw [mem_harrisUnitaryLieModel_iff.mp Z.property, add_neg_cancel]
  have hproj (X : HarrisUnitaryLieAlgebra n I) (hX : X.matrices d = 0) :
      harrisFactorLieProjection n d
        (harrisUnitaryLieModelInclusion n I d (harrisUnitaryLieRealPart n I d X)) = 0 := by
    apply HarrisUnitaryLieAlgebra.ext
    funext u
    change ((2 : ℝ)⁻¹ • (X.matrices - harrisArchimedeanInvolution n I d X.matrices)) d = 0
    rw [Pi.smul_apply, Pi.sub_apply, harrisArchimedeanInvolution_apply_self, hX, star_zero,
      mul_zero, zero_mul, sub_zero, smul_zero]
  have h0 : Y.matrices d = 0 :=
    congrArg (fun X : HarrisUnitaryLieAlgebra n Unit => X.matrices ()) hY
  rw [← (harrisUnitaryLieRealForm n I d).incl_re_add_I_smul_incl_im Y]
  refine hadd _ _ (hreal _ (hmem _) (hproj Y h0)) (hsmul _ _ (hreal _ (hmem _) ?_))
  rw [harrisUnitaryLieRealForm_im_apply]
  refine hproj _ ?_
  rw [HarrisUnitaryLieAlgebra.matrices_smul, Pi.smul_apply, h0, smul_zero]

end Complement

/-! ## Splitting the unitary group and its Lie algebra -/

section Parts

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

/-- The projection of the unitary group is a left inverse of the inclusion. -/
theorem harrisFactorProjection_inclusion (g : (harrisArchimedeanInvolution n Unit ()).unitary) :
    harrisFactorProjection n d (harrisFactorInclusion n d g) = g := by
  apply Subtype.ext
  apply Units.ext
  funext u
  change (Pi.mulSingle d _ : I → Matrix (Fin n) (Fin n) ℂ) d = _
  rw [Pi.mulSingle_eq_same]
  rfl

/-- `incl(g_d)⁻¹ g` lies in the compact factors. -/
theorem harrisFactorInclusion_inv_mul_mem (g : (harrisArchimedeanInvolution n I d).unitary) :
    (harrisFactorInclusion n d (harrisFactorProjection n d g))⁻¹ * g ∈
      harrisFactorComplement n d := by
  rw [harrisFactorComplement, MonoidHom.mem_ker, map_mul, map_inv,
    harrisFactorProjection_inclusion, inv_mul_cancel]

variable (n d) in
/-- `g ↦ incl(g_d)⁻¹ g`, the component of `g` in the compact factors. It is a homomorphism
because the compact factors commute with the factor at `d`. -/
def harrisFactorComplementPart :
    (harrisArchimedeanInvolution n I d).unitary →* harrisFactorComplement n d where
  toFun g := ⟨_, harrisFactorInclusion_inv_mul_mem g⟩
  map_one' := by
    apply Subtype.ext
    change (harrisFactorInclusion n d (harrisFactorProjection n d 1))⁻¹ * 1 = 1
    rw [map_one, map_one, inv_one, one_mul]
  map_mul' g h := by
    apply Subtype.ext
    change (harrisFactorInclusion n d (harrisFactorProjection n d (g * h)))⁻¹ * (g * h) =
      ((harrisFactorInclusion n d (harrisFactorProjection n d g))⁻¹ * g) *
        ((harrisFactorInclusion n d (harrisFactorProjection n d h))⁻¹ * h)
    have hcomm := harrisFactorInclusion_commute (harrisFactorProjection n d h)⁻¹
      (harrisFactorInclusion_inv_mul_mem g)
    rw [map_inv] at hcomm
    rw [map_mul, map_mul, mul_inv_rev]
    calc _ = ((harrisFactorInclusion n d (harrisFactorProjection n d h))⁻¹ *
          ((harrisFactorInclusion n d (harrisFactorProjection n d g))⁻¹ * g)) * h := by
            simp only [mul_assoc]
      _ = _ := by rw [hcomm]; simp only [mul_assoc]

theorem harrisFactorComplementPart_coe (g : (harrisArchimedeanInvolution n I d).unitary) :
    (harrisFactorComplementPart n d g : (harrisArchimedeanInvolution n I d).unitary) =
      (harrisFactorInclusion n d (harrisFactorProjection n d g))⁻¹ * g := rfl

/-- `g = incl(g_d) · (incl(g_d)⁻¹ g)`. -/
theorem harrisFactorInclusion_mul_complementPart (g : (harrisArchimedeanInvolution n I d).unitary) :
    harrisFactorInclusion n d (harrisFactorProjection n d g) *
      (harrisFactorComplementPart n d g : (harrisArchimedeanInvolution n I d).unitary) = g := by
  rw [harrisFactorComplementPart_coe, mul_inv_cancel_left]

variable (n d) in
/-- `Y ↦ Y - incl(Y_d)`, the component of `Y` in the Lie algebra of the compact factors. -/
def harrisFactorComplementLie :
    HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I where
  toFun Y := Y - harrisFactorLieInclusion n d (harrisFactorLieProjection n d Y)
  map_add' Y Z := by
    simp only [map_add]
    abel
  map_smul' c Y := by
    simp only [map_smul, RingHom.id_apply, smul_sub]
  map_lie' {Y Z} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext i
    change ((⁅Y, Z⁆.matrices - Pi.single d (⁅Y, Z⁆.matrices d) :
        I → Matrix (Fin n) (Fin n) ℂ) i) =
      (((Y.matrices - Pi.single d (Y.matrices d)) * (Z.matrices - Pi.single d (Z.matrices d)) -
        (Z.matrices - Pi.single d (Z.matrices d)) * (Y.matrices - Pi.single d (Y.matrices d)) :
          I → Matrix (Fin n) (Fin n) ℂ) i)
    by_cases hi : i = d
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]

theorem harrisFactorComplementLie_apply (Y : HarrisUnitaryLieAlgebra n I) :
    harrisFactorComplementLie n d Y =
      Y - harrisFactorLieInclusion n d (harrisFactorLieProjection n d Y) := rfl

theorem harrisFactorLieProjection_complementLie (Y : HarrisUnitaryLieAlgebra n I) :
    harrisFactorLieProjection n d (harrisFactorComplementLie n d Y) = 0 :=
  harrisFactorLieProjection_sub_inclusion n d Y

theorem harrisFactorComplementLie_inclusion (X : HarrisUnitaryLieAlgebra n Unit) :
    harrisFactorComplementLie n d (harrisFactorLieInclusion n d X) = 0 := by
  rw [harrisFactorComplementLie_apply, harrisFactorLieProjection_inclusion, sub_self]

/-- The inclusion of a curve of the factor at `d` is tangent to the inclusion of its tangent
vector. -/
theorem isHarrisUnitaryTangent_inclusion
    {γ : ℝ → (harrisArchimedeanInvolution n Unit ()).unitary} {X : HarrisUnitaryLieAlgebra n Unit}
    (hγ : IsHarrisUnitaryTangent γ X) :
    IsHarrisUnitaryTangent (fun t => harrisFactorInclusion n d (γ t))
      (harrisFactorLieInclusion n d X) := by
  refine ⟨?_, fun i a b => ?_⟩
  · show harrisFactorInclusion n d (γ 0) = 1
    rw [hγ.1, map_one]
  by_cases hi : i = d
  · subst hi
    have h := hγ.2 () a b
    simpa only [harrisFactorInclusion_val, Pi.mulSingle_eq_same, harrisFactorLieInclusion_matrices,
      Pi.single_eq_same] using h
  · have hconst : (fun t => (((harrisFactorInclusion n d (γ t) :
        (harrisArchimedeanInvolution n I d).unitary) : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
          I → Matrix (Fin n) (Fin n) ℂ) i a b) = fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
      funext t
      rw [harrisFactorInclusion_val, Pi.mulSingle_eq_of_ne hi]
    rw [hconst, harrisFactorLieInclusion_matrices, Pi.single_eq_of_ne hi]
    exact hasDerivAt_const _ _

end Parts

/-! ## Subspaces stable under the compact factors -/

section Stability

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- A subspace stable under the compact factors is stable under their Lie algebra. -/
theorem harrisFactorComplement_lie_mem (hξ : IsHarrisUnitaryDifferential ξK ξ)
    {U : Submodule ℂ W} (hU : ∀ c ∈ harrisFactorComplement n d, ∀ u ∈ U, ξK c u ∈ U)
    {Y : HarrisUnitaryLieAlgebra n I} (hY : harrisFactorLieProjection n d Y = 0)
    {u : W} (hu : u ∈ U) : ξ Y u ∈ U := by
  refine harrisFactorComplementLie_induction (p := fun Y => ξ Y u ∈ U) ?_ ?_ ?_ hY
  · intro Y hYr hYd
    by_contra h
    obtain ⟨g, hg0, hg1⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[ℂ] ℂ) h 1
    have hder := hξ _ _ (isHarrisUnitaryTangent_expCurve Y hYr) u g
    have hf : (fun t => g (ξK (harrisUnitaryExpCurve Y hYr t) u)) = fun _ => (0 : ℂ) := by
      funext t
      have hmem := hU _ (harrisUnitaryExpCurve_mem_complement hYr hYd t) u hu
      have h0 := LinearMap.congr_fun hg0 ⟨_, hmem⟩
      simpa using h0
    rw [hf] at hder
    have h0 : g (ξ Y u) = 0 := hder.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    rw [hg1] at h0
    exact one_ne_zero h0
  · intro Y Z hY hZ
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem hY hZ
  · intro c Y hY
    rw [map_smul, LinearMap.smul_apply]
    exact U.smul_mem c hY

/-- A linear map that commutes with the compact factors on a stable subspace commutes there with
their Lie algebra. -/
theorem harrisFactorComplement_lie_commute (hξ : IsHarrisUnitaryDifferential ξK ξ)
    {U : Submodule ℂ W}
    {A : W →ₗ[ℂ] W} (hA : ∀ c ∈ harrisFactorComplement n d, ∀ u ∈ U, A (ξK c u) = ξK c (A u))
    {Y : HarrisUnitaryLieAlgebra n I} (hY : harrisFactorLieProjection n d Y = 0)
    {u : W} (hu : u ∈ U) : A (ξ Y u) = ξ Y (A u) := by
  refine harrisFactorComplementLie_induction (p := fun Y => A (ξ Y u) = ξ Y (A u)) ?_ ?_ ?_ hY
  · intro Y hYr hYd
    by_contra h
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr h)
    have hder := hξ _ _ (isHarrisUnitaryTangent_expCurve Y hYr) u (ℓ.comp A)
    have hder' := hξ _ _ (isHarrisUnitaryTangent_expCurve Y hYr) (A u) ℓ
    have hf : (fun t => (ℓ.comp A) (ξK (harrisUnitaryExpCurve Y hYr t) u)) =
        fun t => ℓ (ξK (harrisUnitaryExpCurve Y hYr t) (A u)) := by
      funext t
      rw [LinearMap.comp_apply, hA _ (harrisUnitaryExpCurve_mem_complement hYr hYd t) u hu]
    rw [hf] at hder
    have hvalue : ℓ (A (ξ Y u)) = ℓ (ξ Y (A u)) := hder.unique hder'
    exact hℓ (by rw [map_sub, hvalue, sub_self])
  · intro Y Z hY hZ
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hY, hZ]
  · intro c Y hY
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hY]

end Stability

/-! ## The multiplicity space of an irreducible representation of the compact factors -/

section Multiplicity

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W)
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- The restriction of `ξK` to the compact factors. -/
abbrev harrisFactorComplementRep : Representation ℂ (harrisFactorComplement n d) W :=
  ξK.comp (harrisFactorComplement n d).subtype

variable {ξK} (M : Subrepresentation (harrisFactorComplementRep ξK))

/-- The multiplicity space `Hom_{K'}(M, W)` of a subrepresentation `M` of the compact factors. -/
abbrev harrisFactorMultiplicity : Type _ :=
  M.toRepresentation.IntertwiningMap (harrisFactorComplementRep ξK)

omit [Fintype I] in
theorem harrisFactorSubrep_mem {c : (harrisArchimedeanInvolution n I d).unitary}
    (hc : c ∈ harrisFactorComplement n d) {u : W} (hu : u ∈ M.toSubmodule) :
    ξK c u ∈ M.toSubmodule :=
  M.apply_mem_toSubmodule ⟨c, hc⟩ hu

/-- Composition with an endomorphism of the restriction to the compact factors. -/
def harrisFactorPostcomp
    (f : (harrisFactorComplementRep ξK).IntertwiningMap (harrisFactorComplementRep ξK)) :
    Module.End ℂ (harrisFactorMultiplicity M) where
  toFun T := f.comp T
  map_add' T T' := by
    ext m
    change f (T m + T' m) = f (T m) + f (T' m)
    rw [map_add]
  map_smul' c T := by
    ext m
    change f (c • T m) = c • f (T m)
    rw [map_smul]

omit [Fintype I] in
@[simp] theorem harrisFactorPostcomp_apply
    (f : (harrisFactorComplementRep ξK).IntertwiningMap (harrisFactorComplementRep ξK))
    (T : harrisFactorMultiplicity M) (m : M.toSubmodule) :
    harrisFactorPostcomp M f T m = f (T m) := rfl

variable (ξK) in
/-- `ξK(incl h)` commutes with the compact factors. -/
def harrisFactorInclusionIntertwiner (h : (harrisArchimedeanInvolution n Unit ()).unitary) :
    (harrisFactorComplementRep ξK).IntertwiningMap (harrisFactorComplementRep ξK) :=
  (ξK (harrisFactorInclusion n d h)).intertwiningMap_of_isIntertwiningMap _ _ fun c v => by
    change ξK (harrisFactorInclusion n d h) (ξK c v) = ξK c (ξK (harrisFactorInclusion n d h) v)
    rw [← Module.End.mul_apply, ← map_mul, harrisFactorInclusion_commute h c.2, map_mul,
      Module.End.mul_apply]

/-- `ξ(incl X)` commutes with the compact factors. -/
def harrisFactorLieIntertwiner (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (X : HarrisUnitaryLieAlgebra n Unit) :
    (harrisFactorComplementRep ξK).IntertwiningMap (harrisFactorComplementRep ξK) :=
  (ξ (harrisFactorLieInclusion n d X)).intertwiningMap_of_isIntertwiningMap _ _ fun c v => by
    change ξ (harrisFactorLieInclusion n d X) (ξK c v) =
      ξK c (ξ (harrisFactorLieInclusion n d X) v)
    rw [harrisUnitaryDifferential_covariance hξ,
      harrisUnitaryAd_lieInclusion_of_mem_complement c.2]

/-- The factor at `d` acting on the multiplicity space, `h · T = ξK(incl h) ∘ T`. -/
def harrisFactorMultiplicityK :
    Representation ℂ (harrisArchimedeanInvolution n Unit ()).unitary
      (harrisFactorMultiplicity M) where
  toFun h := harrisFactorPostcomp M (harrisFactorInclusionIntertwiner ξK h)
  map_one' := by
    ext T m
    change ξK (harrisFactorInclusion n d 1) (T m) = T m
    rw [map_one, map_one, Module.End.one_apply]
  map_mul' h h' := by
    ext T m
    change ξK (harrisFactorInclusion n d (h * h')) (T m) =
      ξK (harrisFactorInclusion n d h) (ξK (harrisFactorInclusion n d h') (T m))
    rw [map_mul, map_mul, Module.End.mul_apply]

omit [Fintype I] in
@[simp] theorem harrisFactorMultiplicityK_apply (h : (harrisArchimedeanInvolution n Unit ()).unitary)
    (T : harrisFactorMultiplicity M) (m : M.toSubmodule) :
    harrisFactorMultiplicityK M h T m = ξK (harrisFactorInclusion n d h) (T m) := rfl

/-- The Lie algebra of the factor at `d` acting on the multiplicity space,
`X · T = ξ(incl X) ∘ T`. -/
def harrisFactorMultiplicityLie (hξ : IsHarrisUnitaryDifferential ξK ξ) :
    HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (harrisFactorMultiplicity M) where
  toFun X := harrisFactorPostcomp M (harrisFactorLieIntertwiner hξ X)
  map_add' X Y := by
    ext T m
    change ξ (harrisFactorLieInclusion n d (X + Y)) (T m) =
      ξ (harrisFactorLieInclusion n d X) (T m) + ξ (harrisFactorLieInclusion n d Y) (T m)
    rw [map_add, map_add, LinearMap.add_apply]
  map_smul' c X := by
    ext T m
    change ξ (harrisFactorLieInclusion n d (c • X)) (T m) =
      c • ξ (harrisFactorLieInclusion n d X) (T m)
    rw [map_smul, map_smul, LinearMap.smul_apply]
  map_lie' {X Y} := by
    ext T m
    change ξ (harrisFactorLieInclusion n d ⁅X, Y⁆) (T m) = _
    rw [LieHom.map_lie, LieHom.map_lie]
    rfl

@[simp] theorem harrisFactorMultiplicityLie_apply (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (X : HarrisUnitaryLieAlgebra n Unit) (T : harrisFactorMultiplicity M) (m : M.toSubmodule) :
    harrisFactorMultiplicityLie M hξ X T m = ξ (harrisFactorLieInclusion n d X) (T m) := rfl

/-- A `K'`-intertwiner `M → W` commutes with the Lie algebra of the compact factors. -/
theorem harrisFactorMultiplicity_lie_commute (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (T : harrisFactorMultiplicity M) {Y : HarrisUnitaryLieAlgebra n I}
    (hY : harrisFactorLieProjection n d Y = 0) (m : M.toSubmodule)
    (hm : ξ Y m ∈ M.toSubmodule) : T ⟨ξ Y m, hm⟩ = ξ Y (T m) := by
  obtain ⟨A, hA⟩ := LinearMap.exists_extend T.toLinearMap
  have hAT (u : W) (hu : u ∈ M.toSubmodule) : A u = T ⟨u, hu⟩ :=
    LinearMap.congr_fun hA ⟨u, hu⟩
  have hcomm : ∀ c ∈ harrisFactorComplement n d, ∀ u ∈ M.toSubmodule,
      A (ξK c u) = ξK c (A u) := by
    intro c hc u hu
    rw [hAT _ (harrisFactorSubrep_mem M hc hu), hAT u hu]
    exact Representation.IntertwiningMap.isIntertwining _ _ T (⟨c, hc⟩ : harrisFactorComplement n d)
      (⟨u, hu⟩ : M.toSubmodule)
  have h := harrisFactorComplement_lie_commute hξ hcomm hY m.2
  rw [hAT _ hm, hAT _ m.2] at h
  exact h

theorem harrisFactorPartLie_mem (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (Y : HarrisUnitaryLieAlgebra n I) {u : W} (hu : u ∈ M.toSubmodule) :
    ξ (harrisFactorComplementLie n d Y) u ∈ M.toSubmodule :=
  harrisFactorComplement_lie_mem hξ (fun _ hc _ hv => harrisFactorSubrep_mem M hc hv)
    (harrisFactorLieProjection_complementLie Y) hu

/-- The Lie algebra acting on `M` through its component in the compact factors. -/
def harrisFactorPartLie (hξ : IsHarrisUnitaryDifferential ξK ξ) :
    HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ M.toSubmodule where
  toFun Y := (ξ (harrisFactorComplementLie n d Y)).restrict fun _ hu =>
    harrisFactorPartLie_mem M hξ Y hu
  map_add' X Y := by
    ext v
    simp
  map_smul' c X := by
    ext v
    simp
  map_lie' {X Y} := by
    ext v
    change ξ (harrisFactorComplementLie n d ⁅X, Y⁆) (v : W) = _
    rw [LieHom.map_lie, LieHom.map_lie]
    rfl

@[simp] theorem harrisFactorPartLie_apply_coe (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (Y : HarrisUnitaryLieAlgebra n I) (m : M.toSubmodule) :
    (harrisFactorPartLie M hξ Y m : W) = ξ (harrisFactorComplementLie n d Y) m := rfl

/-- The unitary group acting on `M` through its component in the compact factors. -/
def harrisFactorPartK :
    Representation ℂ (harrisArchimedeanInvolution n I d).unitary M.toSubmodule :=
  M.toRepresentation.comp (harrisFactorComplementPart n d)

omit [Fintype I] in
@[simp] theorem harrisFactorPartK_apply_coe (g : (harrisArchimedeanInvolution n I d).unitary)
    (m : M.toSubmodule) :
    (harrisFactorPartK M g m : W) =
      ξK ((harrisFactorInclusion n d (harrisFactorProjection n d g))⁻¹ * g) m := rfl

end Multiplicity

/-! ## Adjoint actions on the two parts -/

section Adjoint

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

theorem harrisFactorComplementLie_matrices_self (Y : HarrisUnitaryLieAlgebra n I) :
    (harrisFactorComplementLie n d Y).matrices d = 0 := by
  change Y.matrices d - (Pi.single d (Y.matrices d) : I → Matrix (Fin n) (Fin n) ℂ) d = 0
  rw [Pi.single_eq_same, sub_self]

theorem harrisFactorComplementLie_matrices_of_ne (Y : HarrisUnitaryLieAlgebra n I) {i : I}
    (hi : i ≠ d) : (harrisFactorComplementLie n d Y).matrices i = Y.matrices i := by
  change Y.matrices i - (Pi.single d (Y.matrices d) : I → Matrix (Fin n) (Fin n) ℂ) i = _
  rw [Pi.single_eq_of_ne hi, sub_zero]

/-- Away from `d`, `incl(g_d)⁻¹ g` has the components of `g`. -/
theorem harrisFactorComplementPart_val_of_ne (g : (harrisArchimedeanInvolution n I d).unitary)
    {i : I} (hi : i ≠ d) :
    ((((harrisFactorComplementPart n d g : harrisFactorComplement n d) :
      (harrisArchimedeanInvolution n I d).unitary) : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
        I → Matrix (Fin n) (Fin n) ℂ) i =
      ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) i := by
  rw [harrisFactorComplementPart_coe, ← map_inv (harrisFactorInclusion n d), Subgroup.coe_mul,
    Units.val_mul, Pi.mul_apply, harrisFactorInclusion_val, Pi.mulSingle_eq_of_ne hi, one_mul]

/-- `Ad(incl(g_d)⁻¹ g)` carries the compact-factor part of `X` to that of `Ad(g) X`. -/
theorem harrisUnitaryAd_complementPart (g : (harrisArchimedeanInvolution n I d).unitary)
    (X : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryAd n I d (harrisFactorComplementPart n d g) (harrisFactorComplementLie n d X) =
      harrisFactorComplementLie n d (harrisUnitaryAd n I d g X) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  rw [matrices_harrisUnitaryAd, Pi.mul_apply, Pi.mul_apply]
  by_cases hi : i = d
  · subst hi
    rw [harrisFactorComplementLie_matrices_self, harrisFactorComplementLie_matrices_self, mul_zero,
      zero_mul]
  · rw [harrisFactorComplementLie_matrices_of_ne _ hi, harrisFactorComplementLie_matrices_of_ne _ hi,
      matrices_harrisUnitaryAd, Pi.mul_apply, Pi.mul_apply, harrisFactorComplementPart_val_of_ne g hi,
      ← Subgroup.coe_inv, ← map_inv (harrisFactorComplementPart n d),
      harrisFactorComplementPart_val_of_ne g⁻¹ hi]

/-- The adjoint action of the factor at `d` on the Lie algebra of the factor at `d`. -/
theorem harrisUnitaryAd_inclusion (h : (harrisArchimedeanInvolution n Unit ()).unitary)
    (X : HarrisUnitaryLieAlgebra n Unit) :
    harrisUnitaryAd n I d (harrisFactorInclusion n d h) (harrisFactorLieInclusion n d X) =
      harrisFactorLieInclusion n d (harrisUnitaryAd n Unit () h X) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  rw [matrices_harrisUnitaryAd, ← map_inv (harrisFactorInclusion n d), Pi.mul_apply, Pi.mul_apply,
    harrisFactorInclusion_val, harrisFactorInclusion_val, harrisFactorLieInclusion_matrices,
    harrisFactorLieInclusion_matrices, matrices_harrisUnitaryAd]
  by_cases hi : i = d
  · subst hi
    simp only [Pi.single_eq_same, Pi.mulSingle_eq_same, Pi.mul_apply]
  · simp [Pi.single_eq_of_ne hi, Pi.mulSingle_eq_of_ne hi]

end Adjoint

/-- In the coordinates of a basis of the left factor, `1 ⊗ f` acts by `f` on each coordinate. -/
theorem equivFinsuppOfBasisLeft_lTensor_apply {A B B' κ : Type*} [DecidableEq κ] [AddCommGroup A]
    [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
    (b : Module.Basis κ ℂ A) (f : B →ₗ[ℂ] B') (t : A ⊗[ℂ] B) (j : κ) :
    TensorProduct.equivFinsuppOfBasisLeft b (f.lTensor A t) j =
      f (TensorProduct.equivFinsuppOfBasisLeft b t j) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.lTensor_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, map_add]

/-- A nonzero element of `A ⊗ B` has a nonzero coordinate along a basis of `A`; the coordinate
maps commute with `1 ⊗ f`. -/
theorem exists_tensorCoordinate_ne_zero {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {t : A ⊗[ℂ] B} (ht : t ≠ 0) :
    ∃ φ : A ⊗[ℂ] B →ₗ[ℂ] B, φ t ≠ 0 ∧
      ∀ (f : B →ₗ[ℂ] B) (u : A ⊗[ℂ] B), φ (f.lTensor A u) = f (φ u) := by
  classical
  let b := Module.Free.chooseBasis ℂ A
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := B) b
  obtain ⟨j, hj⟩ : ∃ j, E t j ≠ 0 :=
    DFunLike.ne_iff.mp ((LinearEquiv.map_ne_zero_iff E).mpr ht)
  exact ⟨(Finsupp.lapply j) ∘ₗ E.toLinearMap, hj,
    fun f u => equivFinsuppOfBasisLeft_lTensor_apply b f u j⟩

/-- If `a ⊗ x` lies in `A ⊗ S₁` for some `a ≠ 0`, then `x ∈ S₁`. -/
theorem mem_of_tmul_mem_range_lTensor {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (S₁ : Submodule ℂ B) {a : A} (ha : a ≠ 0) {x : B}
    (h : a ⊗ₜ[ℂ] x ∈ LinearMap.range (S₁.subtype.lTensor A)) : x ∈ S₁ := by
  classical
  let b := Module.Free.chooseBasis ℂ A
  obtain ⟨j, hj⟩ : ∃ j, b.repr a j ≠ 0 :=
    DFunLike.ne_iff.mp ((LinearEquiv.map_ne_zero_iff b.repr).mpr ha)
  obtain ⟨t, ht⟩ := h
  have hc := congrArg (fun t => TensorProduct.equivFinsuppOfBasisLeft b t j) ht
  simp only [equivFinsuppOfBasisLeft_lTensor_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply] at hc
  have hmem : b.repr a j • x ∈ S₁ := by
    rw [← hc]
    exact (TensorProduct.equivFinsuppOfBasisLeft b t j).2
  exact (Submodule.smul_mem_iff S₁ hj).mp hmem

/-! ## Evaluation on the multiplicity space -/

section Evaluation

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

/-- The evaluation `M ⊗ Hom_{K'}(M, W) → W`, `m ⊗ T ↦ T m`. -/
def harrisFactorEvaluation : M.toSubmodule ⊗[ℂ] harrisFactorMultiplicity M →ₗ[ℂ] W :=
  intertwinerTensorEvaluation M.toRepresentation (harrisFactorComplementRep ξK) ∘ₗ
    (TensorProduct.comm ℂ M.toSubmodule (harrisFactorMultiplicity M)).toLinearMap

omit [Fintype I] in
@[simp] theorem harrisFactorEvaluation_tmul (m : M.toSubmodule) (T : harrisFactorMultiplicity M) :
    harrisFactorEvaluation M (m ⊗ₜ T) = T m := by
  change intertwinerTensorEvaluation M.toRepresentation (harrisFactorComplementRep ξK)
    (T ⊗ₜ m) = T m
  exact CommutingFamily.evalHom_tmul _ _ T m

/-- The inclusion `M → W` as an element of the multiplicity space. -/
def harrisFactorMultiplicityInclusion : harrisFactorMultiplicity M :=
  M.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl

omit [Fintype I] in
@[simp] theorem harrisFactorMultiplicityInclusion_apply (m : M.toSubmodule) :
    harrisFactorMultiplicityInclusion M m = m := rfl

omit [Fintype I] in
/-- An atom `M` has a nonzero vector. -/
theorem harrisFactor_exists_ne_zero (hM : IsAtom M) : ∃ m : M.toSubmodule, m ≠ 0 := by
  have hne : M.toSubmodule ≠ ⊥ := fun h =>
    hM.ne_bot (Subrepresentation.toSubmodule_injective (by exact h))
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨⟨m, hm⟩, fun h => hm0 (congrArg Subtype.val h)⟩

omit [Fintype I] in
/-- The evaluation intertwines `ρ_M(g) ⊗ (g_d acting on the multiplicity space)` with `ξK(g)`. -/
theorem harrisFactorEvaluation_map (g : (harrisArchimedeanInvolution n I d).unitary)
    (t : M.toSubmodule ⊗[ℂ] harrisFactorMultiplicity M) :
    harrisFactorEvaluation M (TensorProduct.map (harrisFactorPartK M g)
      (harrisFactorMultiplicityK M (harrisFactorProjection n d g)) t) =
      ξK g (harrisFactorEvaluation M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m T =>
    rw [TensorProduct.map_tmul, harrisFactorEvaluation_tmul, harrisFactorEvaluation_tmul,
      harrisFactorMultiplicityK_apply]
    have h := Representation.IntertwiningMap.isIntertwining _ _ T
      (harrisFactorComplementPart n d g) m
    change ξK _ (T (M.toRepresentation (harrisFactorComplementPart n d g) m)) = _
    rw [h]
    change ξK (harrisFactorInclusion n d (harrisFactorProjection n d g))
      (ξK ((harrisFactorComplementPart n d g : harrisFactorComplement n d) :
        (harrisArchimedeanInvolution n I d).unitary) (T m)) = _
    rw [← Module.End.mul_apply, ← map_mul, harrisFactorInclusion_mul_complementPart]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The evaluation intertwines `π_M(X) ⊗ 1 + 1 ⊗ (X_d acting on the multiplicity space)` with
`ξ(X)`. -/
theorem harrisFactorEvaluation_lie (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (X : HarrisUnitaryLieAlgebra n I) (t : M.toSubmodule ⊗[ℂ] harrisFactorMultiplicity M) :
    harrisFactorEvaluation M (harrisFactorTensorLie n d (harrisFactorPartLie M hξ)
      (harrisFactorMultiplicityLie M hξ) X t) = ξ X (harrisFactorEvaluation M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m T =>
    simp only [harrisFactorTensorLie]
    rw [lieTensorRepresentation_tmul, map_add, harrisFactorEvaluation_tmul,
      harrisFactorEvaluation_tmul, harrisFactorEvaluation_tmul, LieHom.comp_apply,
      harrisFactorMultiplicityLie_apply]
    have hm := harrisFactorPartLie_mem M hξ X m.2
    have h1 : T (harrisFactorPartLie M hξ X m) = ξ (harrisFactorComplementLie n d X) (T m) :=
      harrisFactorMultiplicity_lie_commute M hξ T (harrisFactorLieProjection_complementLie X) m hm
    rw [h1, ← LinearMap.add_apply, ← map_add, harrisFactorComplementLie_apply, sub_add_cancel]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The factor at `d` acts on the multiplicity space compatibly with its action on `W`. -/
theorem harrisFactorEvaluation_lTensor (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (X : HarrisUnitaryLieAlgebra n Unit) (t : M.toSubmodule ⊗[ℂ] harrisFactorMultiplicity M) :
    harrisFactorEvaluation M ((harrisFactorMultiplicityLie M hξ X).lTensor M.toSubmodule t) =
      ξ (harrisFactorLieInclusion n d X) (harrisFactorEvaluation M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m T =>
    rw [LinearMap.lTensor_tmul, harrisFactorEvaluation_tmul, harrisFactorEvaluation_tmul,
      harrisFactorMultiplicityLie_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype I] in
/-- **Injectivity.** For an irreducible `M`, the evaluation is injective. -/
theorem harrisFactorEvaluation_injective [FiniteDimensional ℂ W] (hM : IsAtom M) :
    Function.Injective (harrisFactorEvaluation M) := by
  have := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom M hM
  exact (intertwinerTensorEvaluation_injective M.toRepresentation
    (harrisFactorComplementRep ξK)).comp (TensorProduct.comm ℂ _ _).injective

/-- **Surjectivity.** For an irreducible `M` and an irreducible `ξ`, the evaluation is
surjective. -/
theorem harrisFactorEvaluation_surjective (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hirr : IsIrreducibleLieRepresentation ξ) (hM : IsAtom M) :
    Function.Surjective (harrisFactorEvaluation M) := by
  rw [← LinearMap.range_eq_top]
  have hstab : ∀ (X : HarrisUnitaryLieAlgebra n I), ∀ w ∈ LinearMap.range (harrisFactorEvaluation M),
      ξ X w ∈ LinearMap.range (harrisFactorEvaluation M) := by
    rintro X w ⟨t, rfl⟩
    exact ⟨_, harrisFactorEvaluation_lie M hξ X t⟩
  rcases hirr.2 _ hstab with h | h
  · exfalso
    obtain ⟨m, hm⟩ := harrisFactor_exists_ne_zero M hM
    have hmem : (m : W) ∈ LinearMap.range (harrisFactorEvaluation M) :=
      ⟨m ⊗ₜ harrisFactorMultiplicityInclusion M, by
        rw [harrisFactorEvaluation_tmul, harrisFactorMultiplicityInclusion_apply]⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hm (Subtype.ext hmem)
  · exact h

/-- **The coefficient system splits at `d`.** For an irreducible representation `M` of the
compact factors in `W`, evaluation is an isomorphism `M ⊗ Hom_{K'}(M, W) ≃ W`. -/
def harrisFactorEvaluationEquiv [FiniteDimensional ℂ W] (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hirr : IsIrreducibleLieRepresentation ξ) (hM : IsAtom M) :
    M.toSubmodule ⊗[ℂ] harrisFactorMultiplicity M ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective (harrisFactorEvaluation M)
    ⟨harrisFactorEvaluation_injective M hM, harrisFactorEvaluation_surjective M hξ hirr hM⟩

@[simp] theorem harrisFactorEvaluationEquiv_apply [FiniteDimensional ℂ W]
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirr : IsIrreducibleLieRepresentation ξ)
    (hM : IsAtom M) (t : M.toSubmodule ⊗[ℂ] harrisFactorMultiplicity M) :
    harrisFactorEvaluationEquiv M hξ hirr hM t = harrisFactorEvaluation M t := rfl

end Evaluation

/-! ## The multiplicity space as a coefficient system of the factor at `d` -/

section MultiplicityCoefficient

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

omit [Fintype I] [FiniteDimensional ℂ W] in
/-- The multiplicity space of an atom `M` is nonzero. -/
theorem harrisFactorMultiplicity_nontrivial (hM : IsAtom M) :
    Nontrivial (harrisFactorMultiplicity M) := by
  obtain ⟨m₀, hm₀⟩ := harrisFactor_exists_ne_zero M hM
  refine ⟨⟨harrisFactorMultiplicityInclusion M, 0, fun h => hm₀ ?_⟩⟩
  have h1 : harrisFactorMultiplicityInclusion M m₀ = (0 : harrisFactorMultiplicity M) m₀ := by
    rw [h]
  rw [harrisFactorMultiplicityInclusion_apply, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply] at h1
  exact Subtype.ext h1

omit [Fintype I] in
/-- The multiplicity space of a finite-dimensional `W` is finite-dimensional: it embeds in the
linear maps `M → W`. -/
instance harrisFactorMultiplicity_finiteDimensional :
    FiniteDimensional ℂ (harrisFactorMultiplicity M) := by
  let j : harrisFactorMultiplicity M →ₗ[ℂ] (M.toSubmodule →ₗ[ℂ] W) :=
    { toFun := fun T => T.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective j (Representation.IntertwiningMap.toLinearMap_injective _ _)

omit [FiniteDimensional ℂ W] in
/-- If a subspace `S₁` of the multiplicity space is stable under `𝔤𝔩_n(ℂ)`, then `M ⊗ S₁` is
stable under `∏ 𝔤𝔩_n(ℂ)`. -/
theorem harrisFactorTensorLie_lTensor_mem (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (S₁ : Submodule ℂ (harrisFactorMultiplicity M))
    (hS₁ : ∀ (X : HarrisUnitaryLieAlgebra n Unit), ∀ w ∈ S₁,
      harrisFactorMultiplicityLie M hξ X w ∈ S₁)
    (X : HarrisUnitaryLieAlgebra n I) (t₁ : M.toSubmodule ⊗[ℂ] S₁) :
    harrisFactorTensorLie n d (harrisFactorPartLie M hξ) (harrisFactorMultiplicityLie M hξ) X
        (S₁.subtype.lTensor M.toSubmodule t₁) ∈
      LinearMap.range (S₁.subtype.lTensor M.toSubmodule) := by
  induction t₁ using TensorProduct.inductionOn with
  | tmul m s =>
    simp only [harrisFactorTensorLie]
    rw [LinearMap.lTensor_tmul, lieTensorRepresentation_tmul]
    refine add_mem ⟨harrisFactorPartLie M hξ X m ⊗ₜ s, LinearMap.lTensor_tmul _ _ _ _⟩ ?_
    refine ⟨m ⊗ₜ ⟨harrisFactorMultiplicityLie M hξ (harrisFactorLieProjection n d X) s,
      hS₁ (harrisFactorLieProjection n d X) s s.2⟩, ?_⟩
    rw [LinearMap.lTensor_tmul]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy

/-- **Irreducibility.** The multiplicity space of an irreducible `M` is an irreducible
representation of `𝔤𝔩_n(ℂ)`. -/
theorem harrisFactorMultiplicity_isIrreducible (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hirr : IsIrreducibleLieRepresentation ξ) (hM : IsAtom M) :
    IsIrreducibleLieRepresentation (harrisFactorMultiplicityLie M hξ) := by
  have := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom M hM
  obtain ⟨m₀, hm₀⟩ := harrisFactor_exists_ne_zero M hM
  refine ⟨harrisFactorMultiplicity_nontrivial M hM, fun S₁ hS₁ => ?_⟩
  have hU : ∀ (X : HarrisUnitaryLieAlgebra n I),
      ∀ w ∈ LinearMap.range (harrisFactorEvaluation M ∘ₗ S₁.subtype.lTensor M.toSubmodule),
      ξ X w ∈ LinearMap.range (harrisFactorEvaluation M ∘ₗ S₁.subtype.lTensor M.toSubmodule) := by
    rintro X w ⟨t₁, rfl⟩
    obtain ⟨t₂, ht₂⟩ := harrisFactorTensorLie_lTensor_mem M hξ S₁ hS₁ X t₁
    refine ⟨t₂, ?_⟩
    rw [LinearMap.comp_apply, ht₂, harrisFactorEvaluation_lie, LinearMap.comp_apply]
  rcases hirr.2 _ hU with h | h
  · left
    rw [eq_bot_iff]
    intro T hT
    rw [Submodule.mem_bot]
    apply intertwiner_eval_injective M.toRepresentation (harrisFactorComplementRep ξK) hm₀
    have hmem : (harrisFactorEvaluation M ∘ₗ S₁.subtype.lTensor M.toSubmodule)
        (m₀ ⊗ₜ ⟨T, hT⟩) ∈
        LinearMap.range (harrisFactorEvaluation M ∘ₗ S₁.subtype.lTensor M.toSubmodule) :=
      LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      harrisFactorEvaluation_tmul] at hmem
    change T m₀ = (0 : harrisFactorMultiplicity M) m₀
    rw [Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
    exact hmem
  · right
    rw [eq_top_iff]
    intro T _
    apply mem_of_tmul_mem_range_lTensor S₁ hm₀
    have hw : harrisFactorEvaluation M (m₀ ⊗ₜ T) ∈
        LinearMap.range (harrisFactorEvaluation M ∘ₗ S₁.subtype.lTensor M.toSubmodule) := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨t₁, ht₁⟩ := hw
    rw [LinearMap.comp_apply] at ht₁
    exact ⟨t₁, harrisFactorEvaluation_injective M hM ht₁⟩

/-- **Highest weight.** The multiplicity space of an irreducible `M` has highest weight the
component at `d` of the highest weight of `ξ`. -/
theorem harrisFactorMultiplicity_highestWeight (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hirr : IsIrreducibleLieRepresentation ξ) (hM : IsAtom M) {κ : I → Fin n → ℤ}
    (hκ : IsHarrisUnitaryHighestWeight ξ κ) :
    IsHarrisUnitaryHighestWeight (harrisFactorMultiplicityLie M hξ) (fun _ => κ d) := by
  obtain ⟨w, hw0, hup, hdiag⟩ := hκ
  obtain ⟨e, he⟩ : ∃ e : (M.toSubmodule ⊗[ℂ] harrisFactorMultiplicity M) ≃ₗ[ℂ] W,
      ∀ t, e t = harrisFactorEvaluation M t :=
    ⟨harrisFactorEvaluationEquiv M hξ hirr hM, fun _ => rfl⟩
  have ht : e.symm w ≠ 0 := (LinearEquiv.map_ne_zero_iff e.symm).mpr hw0
  obtain ⟨φ, hφ, hnat⟩ := exists_tensorCoordinate_ne_zero ht
  have hlt : ∀ X : HarrisUnitaryLieAlgebra n Unit,
      (harrisFactorMultiplicityLie M hξ X).lTensor M.toSubmodule (e.symm w) =
        e.symm (ξ (harrisFactorLieInclusion n d X) w) := by
    intro X
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he, harrisFactorEvaluation_lTensor M hξ, ← he,
      LinearEquiv.apply_symm_apply]
  have hincl_zero : ∀ (X : HarrisUnitaryLieAlgebra n Unit) (i : I), i ≠ d →
      (harrisFactorLieInclusion n d X).matrices i = 0 := fun X i hi => by
    rw [harrisFactorLieInclusion_matrices, Pi.single_eq_of_ne hi]
  have hincl (X : HarrisUnitaryLieAlgebra n Unit) {p : Fin n → Fin n → Prop}
      (hX : ∀ (u : Unit) (a c : Fin n), p a c → X.matrices u a c = 0) :
      ∀ (i : I) (a c : Fin n), p a c → (harrisFactorLieInclusion n d X).matrices i a c = 0 := by
    intro i a c hac
    by_cases hi : i = d
    · subst hi
      rw [harrisFactorLieInclusion_matrices, Pi.single_eq_same]
      exact hX () a c hac
    · rw [hincl_zero X i hi, Matrix.zero_apply]
  have hsum : ∀ X : HarrisUnitaryLieAlgebra n Unit,
      (∑ i, ∑ k, (κ i k : ℂ) * (harrisFactorLieInclusion n d X).matrices i k k) =
        ∑ u : Unit, ∑ k, (((fun _ : Unit => κ d) u k : ℤ) : ℂ) * X.matrices u k k := by
    intro X
    rw [Finset.sum_eq_single d (fun i _ hi => by simp [hincl_zero X i hi])
      (fun h => absurd (Finset.mem_univ d) h)]
    simp [harrisFactorLieInclusion_matrices]
  refine ⟨φ (e.symm w), hφ, fun X hX => ?_, fun X hX => ?_⟩
  · have h0 : ξ (harrisFactorLieInclusion n d X) w = 0 :=
      hup (harrisFactorLieInclusion n d X) (hincl X (p := fun a c => c ≤ a) hX)
    rw [← hnat (harrisFactorMultiplicityLie M hξ X), hlt, h0, map_zero, map_zero]
  · have h1 := hdiag (harrisFactorLieInclusion n d X) (hincl X (p := fun a c => a ≠ c) hX)
    rw [← hnat (harrisFactorMultiplicityLie M hξ X), hlt, h1, map_smul, map_smul, hsum]

omit [FiniteDimensional ℂ W] in
/-- **Differential.** On the multiplicity space of an irreducible `M`, the action of `𝔤𝔩_n(ℂ)` is
the differential of the action of the factor at `d`. -/
theorem isHarrisUnitaryDifferential_harrisFactorMultiplicity
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (hM : IsAtom M) :
    IsHarrisUnitaryDifferential (harrisFactorMultiplicityK M) (harrisFactorMultiplicityLie M hξ) := by
  have := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom M hM
  obtain ⟨m₀, hm₀⟩ := harrisFactor_exists_ne_zero M hM
  let j : harrisFactorMultiplicity M →ₗ[ℂ] W :=
    { toFun := fun T => T m₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j :=
    intertwiner_eval_injective M.toRepresentation (harrisFactorComplementRep ξK) hm₀
  obtain ⟨F, hF⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.mpr hj)
  have hF' (T : harrisFactorMultiplicity M) : F (T m₀) = T := LinearMap.congr_fun hF T
  intro γ X hγ T ℓ
  have h := hξ _ _ (isHarrisUnitaryTangent_inclusion (d := d) hγ) (T m₀) (ℓ.comp F)
  convert h using 1
  · funext t
    rw [LinearMap.comp_apply, ← harrisFactorMultiplicityK_apply M (γ t) T m₀, hF']
  · rw [LinearMap.comp_apply, ← harrisFactorMultiplicityLie_apply M hξ X T m₀, hF']

end MultiplicityCoefficient

/-! ## Compatibility of the group and Lie algebra actions -/

section Covariance

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

/-- `ρ_M(g) π_M(X) = π_M(Ad(g) X) ρ_M(g)` on `M`. -/
theorem harrisFactorPart_covariance (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (g : (harrisArchimedeanInvolution n I d).unitary) (X : HarrisUnitaryLieAlgebra n I)
    (m : M.toSubmodule) :
    harrisFactorPartK M g (harrisFactorPartLie M hξ X m) =
      harrisFactorPartLie M hξ (harrisUnitaryAd n I d g X) (harrisFactorPartK M g m) := by
  apply Subtype.ext
  simp only [harrisFactorPartK_apply_coe, harrisFactorPartLie_apply_coe]
  rw [← harrisFactorComplementPart_coe, harrisUnitaryDifferential_covariance hξ,
    harrisUnitaryAd_complementPart]

/-- The actions of `K₀,∞` and `∏ 𝔤𝔩_n(ℂ)` on `M` are compatible. -/
theorem harrisFactorPart_hcov (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I) (m : M.toSubmodule) :
    (harrisFactorPartK M).comp (harrisUnitaryK n I d).subtype k (harrisFactorPartLie M hξ X m) =
      harrisFactorPartLie M hξ ((harrisUnitaryPair n I d).ad k X)
        ((harrisFactorPartK M).comp (harrisUnitaryK n I d).subtype k m) :=
  harrisFactorPart_covariance M hξ k X m

/-- `h · (X · T) = (Ad(h) X) · (h · T)` on the multiplicity space. -/
theorem harrisFactorMultiplicity_covariance (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (h : (harrisArchimedeanInvolution n Unit ()).unitary) (X : HarrisUnitaryLieAlgebra n Unit)
    (T : harrisFactorMultiplicity M) :
    harrisFactorMultiplicityK M h (harrisFactorMultiplicityLie M hξ X T) =
      harrisFactorMultiplicityLie M hξ (harrisUnitaryAd n Unit () h X)
        (harrisFactorMultiplicityK M h T) := by
  ext m
  change ξK (harrisFactorInclusion n d h) (ξ (harrisFactorLieInclusion n d X) (T m)) =
    ξ (harrisFactorLieInclusion n d (harrisUnitaryAd n Unit () h X))
      (ξK (harrisFactorInclusion n d h) (T m))
  rw [harrisUnitaryDifferential_covariance hξ, harrisUnitaryAd_inclusion]

/-- The actions of `harrisUnitaryK n Unit ()` and `𝔤𝔩_n(ℂ)` on the multiplicity space are
compatible. -/
theorem harrisFactorMultiplicity_hcov (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (k : harrisUnitaryK n Unit ()) (X : HarrisUnitaryLieAlgebra n Unit)
    (T : harrisFactorMultiplicity M) :
    (harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype k
        (harrisFactorMultiplicityLie M hξ X T) =
      harrisFactorMultiplicityLie M hξ ((harrisUnitaryPair n Unit ()).ad k X)
        ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype k T) :=
  harrisFactorMultiplicity_covariance M hξ k X T

/-- The evaluation `M ⊗ Hom_{K'}(M, W) → W` as an intertwiner of modules of
`harrisUnitaryPair n I d`, where `K₀,∞` acts on `M ⊗ Hom_{K'}(M, W)` through
`harrisFactorTensorK` and `∏ 𝔤𝔩_n(ℂ)` through `harrisFactorTensorLie`. -/
def harrisFactorEvaluationIntertwiner (hξ : IsHarrisUnitaryDifferential ξK ξ) :
    HarishChandraPair.coefficientIntertwiners
      (harrisFactorTensorK n d ((harrisFactorPartK M).comp (harrisUnitaryK n I d).subtype)
        ((harrisFactorMultiplicityK M).comp (harrisUnitaryK n Unit ()).subtype))
      (harrisFactorTensorLie n d (harrisFactorPartLie M hξ) (harrisFactorMultiplicityLie M hξ))
      (ξK.comp (harrisUnitaryK n I d).subtype) ξ :=
  ⟨harrisFactorEvaluation M, HarishChandraPair.mem_coefficientIntertwiners.mpr
    ⟨fun k t => harrisFactorEvaluation_map M k t, fun X t => harrisFactorEvaluation_lie M hξ X t⟩⟩

end Covariance

/-! ## Existence of an irreducible representation of the compact factors -/

/-- A nonzero finite-dimensional `W` contains an irreducible representation of the compact
factors. -/
theorem harrisFactor_exists_isAtom {n : ℕ} {I : Type} [DecidableEq I] {d : I}
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W) :
    ∃ M : Subrepresentation (harrisFactorComplementRep ξK), IsAtom M := by
  have hne : (⊤ : Subrepresentation (harrisFactorComplementRep ξK)) ≠ ⊥ := by
    intro h
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hmem : w ∈ (⊤ : Subrepresentation (harrisFactorComplementRep ξK)).toSubmodule :=
      Submodule.mem_top
    rw [h] at hmem
    exact hw ((Submodule.mem_bot ℂ).mp hmem)
  obtain ⟨M, -, hM⟩ := Clifford.exists_isAtom_le (harrisFactorComplementRep ξK) hne
  exact ⟨M, hM⟩

end Langlands.Shimura
