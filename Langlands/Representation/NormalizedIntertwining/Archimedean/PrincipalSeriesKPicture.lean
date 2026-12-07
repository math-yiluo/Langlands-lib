import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesFlatSection
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule

/-!
# Restriction to `K` and flat sections of inductions of character blocks

For inductions `I(π, s)` of character blocks with a flat weight `h`, the restriction to `K` of
`K`-finite functions is injective, and multiplication by `h_{t - s}` identifies `I(π, s)` with
`I(π, t)` compatibly with restriction to `K` and with right translation by `K`. The right
derivatives of flat sections depend affinely on the parameter. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Right derivatives of finite sums -/

theorem rightDerivative_finsetSum {ι : Type*} (s : Finset ι)
    (u : ι → Langlands.GeneralLinear N F → ℂ)
    (hu : ∀ i, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (u i)) (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X (∑ i ∈ s, u i) =
      ∑ i ∈ s, rightDerivative (matrixModel F N) X (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext g
    simp [rightDerivative]
    rfl
  | insert a s ha ih =>
    have hs : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (∑ i ∈ s, u i) := by
      have h := contMDiff_finsetSum (t := s) (fun i _ => hu i)
      convert h using 1
      funext g
      simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rightDerivative_add (hu a) hs X, ih]

namespace FlatWeight

variable (h : FlatWeight F B)

theorem smooth_ofReal_L (l : Fin B.length) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => (h.L l g : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp_contMDiff (h.smooth l)

theorem smooth_logSum (t : Fin B.length → ℂ) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun g => ∑ l, t l * (h.L l g : ℂ)) :=
  contMDiff_finsetSum fun l _ => (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    (contMDiff_const.prodMk_space (h.smooth_ofReal_L l))

theorem rightDerivative_logSum (t : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F)
    (g : Langlands.GeneralLinear N F) :
    rightDerivative (matrixModel F N) X (fun g => ∑ l, t l * (h.L l g : ℂ)) g =
      ∑ l, t l * rightDerivative (matrixModel F N) X (fun g => (h.L l g : ℂ)) g := by
  have hfun : (fun g => ∑ l, t l * (h.L l g : ℂ)) =
      ∑ l, (t l • fun g => (h.L l g : ℂ)) := by
    funext g
    simp [Finset.sum_apply]
  have hsm : ∀ l, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (t l • fun g => (h.L l g : ℂ)) :=
    fun l => ((t l • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp
      (h.smooth_ofReal_L l)
  rw [hfun, rightDerivative_finsetSum _ _ hsm, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rightDerivative_smul (h.smooth_ofReal_L l)]
  rfl

theorem hasMFDerivAt_translate {u : Langlands.GeneralLinear N F → ℂ}
    (hu : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ u) (g : Langlands.GeneralLinear N F) :
    HasMFDerivAt (matrixModel F N) 𝓘(ℝ, ℂ) (fun y => u (g * y)) 1
      (mfderiv (matrixModel F N) 𝓘(ℝ, ℂ) (fun y => u (g * y)) 1) :=
  ((hu.comp (contMDiff_mul_left (I := matrixModel F N) (a := g))).mdifferentiableAt
    (by simp)).hasMFDerivAt

/-- The right derivative of a flat section:
`R(X)(h_t f) = h_t (R(X) f + (∑_l t_l R(X) L_l) f)`. -/
theorem rightDerivative_flat (t : Fin B.length → ℂ) {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (X : Matrix (Fin N) (Fin N) F)
    (g : Langlands.GeneralLinear N F) :
    rightDerivative (matrixModel F N) X (h.flat t f) g =
      h.toFun t g * (rightDerivative (matrixModel F N) X f g +
        (∑ l, t l * rightDerivative (matrixModel F N) X (fun g => (h.L l g : ℂ)) g) * f g) := by
  let φ : Langlands.GeneralLinear N F → ℂ := fun g => ∑ l, t l * (h.L l g : ℂ)
  have hφ := hasMFDerivAt_translate (h.smooth_logSum t) g
  have hq := hasMFDerivAt_translate hf g
  have hexp : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.exp (φ (g * 1))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (φ (g * 1)))).restrictScalars ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ)
  have hp := HasMFDerivAt.comp (1 : Langlands.GeneralLinear N F) (g := Complex.exp)
    (f := fun y => φ (g * y)) hexp hφ
  have hprod := hp.mul hq
  have hD := hprod.mfderiv
  have hfun : (fun y => h.flat t f (g * y)) =
      (Complex.exp ∘ fun y => φ (g * y)) * fun y => f (g * y) := rfl
  change mfderiv (matrixModel F N) 𝓘(ℝ, ℂ) (fun y => h.flat t f (g * y)) 1 X = _
  rw [hfun, hD]
  have hR : rightDerivative (matrixModel F N) X φ g =
      ∑ l, t l * rightDerivative (matrixModel F N) X (fun g => (h.L l g : ℂ)) g :=
    h.rightDerivative_logSum t X g
  simp only [mul_one, Function.comp_apply]
  change Complex.exp (φ g) * rightDerivative (matrixModel F N) X f g +
      f g * (rightDerivative (matrixModel F N) X φ g * Complex.exp (φ g)) = _
  rw [hR]
  change _ = Complex.exp (φ g) * (rightDerivative (matrixModel F N) X f g + _)
  ring

end FlatWeight

/-! ### Restriction to `K` -/

/-- Restriction of functions on `GL_N(F)` to `K`. -/
def kRestriction (V : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)) :
    V →ₗ[ℂ] (unitaryCompact F N → ℂ) where
  toFun f k := (f : Langlands.GeneralLinear N F → ℂ) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem kRestriction_apply (V : Submodule ℂ (Langlands.GeneralLinear N F → ℂ)) (f : V)
    (k : unitaryCompact F N) :
    kRestriction V f k = (f : Langlands.GeneralLinear N F → ℂ) k := rfl

variable {π : Blocks F B} (χ : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →* ℂˣ)

/-- A `K`-finite function of an induction of character blocks is determined by its restriction
to `K`. -/
theorem eq_of_kRestriction_eq (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    {s : Fin B.length → ℂ} {f₁ f₂ : inducedKFinite π s}
    (hf : kRestriction _ f₁ = kRestriction _ f₂) : f₁ = f₂ := by
  apply Subtype.ext
  funext g
  obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) g
  have h1 : ∀ f : inducedKFinite π s,
      (f : Langlands.GeneralLinear N F → ℂ) (u.val * B.leviEmbedding F m * k.val) =
        characterInducingMultiplier χ s m * kRestriction _ f k := by
    intro f
    rw [mul_assoc]
    refine ((f.2.1.2 []).1 u.val u.2 _).trans ?_
    exact inducedKFinite_character_covariance χ hχ f m k.val
  rw [h1, h1, hf]

theorem kRestriction_injective
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
    (s : Fin B.length → ℂ) : Function.Injective (kRestriction (inducedKFinite π s)) :=
  fun _ _ hf => eq_of_kRestriction_eq χ hχ hf

/-! ### Shifting the parameter by flat sections -/

namespace FlatWeight

variable (h : FlatWeight F B)
  (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (χ i g : ℂ) * v.val 1)
  (hχmem : ∀ i, (fun x => (χ i x : ℂ)) ∈ (π i).space)

/-- The flat identification `I(π, s) → I(π, t)`, `f ↦ h_{t - s} f`. -/
def shift (s t : Fin B.length → ℂ) : inducedKFinite π s →ₗ[ℂ] inducedKFinite π t where
  toFun f := ⟨h.flat (t - s) f, by
    simpa using h.flat_mem_inducedKFinite χ hχ hχmem (t - s) f⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    funext g
    change h.toFun (t - s) g * (f₁.val g + f₂.val g) =
      h.toFun (t - s) g * f₁.val g + h.toFun (t - s) g * f₂.val g
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext g
    change h.toFun (t - s) g * (c * f.val g) = c * (h.toFun (t - s) g * f.val g)
    ring

theorem shift_apply_coe (s t : Fin B.length → ℂ) (f : inducedKFinite π s) :
    ((h.shift χ hχ hχmem s t f : inducedKFinite π t) : Langlands.GeneralLinear N F → ℂ) =
      h.flat (t - s) f := rfl

@[simp]
theorem kRestriction_shift (s t : Fin B.length → ℂ) (f : inducedKFinite π s) :
    kRestriction _ (h.shift χ hχ hχmem s t f) = kRestriction _ f := by
  funext k
  change h.toFun (t - s) k.val * f.val k.val = f.val k.val
  rw [h.apply_compact _ k.2, one_mul]

/-- `shift s t` does not change compact pictures. -/
@[simp]
theorem compactRestriction_shift (s t : Fin B.length → ℂ) (f : inducedKFinite π s) :
    compactRestriction (h.shift χ hχ hχmem s t f) = compactRestriction f := by
  have hadd := FlatSection.inducingCharacter_add (F := F) (B := B) s (t - s)
  rw [show s + (t - s) = t by abel] at hadd
  funext k m
  change (inducingCharacter B t m)⁻¹ *
      (h.toFun (t - s) (B.leviEmbedding F m * k.val) * f.val (B.leviEmbedding F m * k.val)) =
    (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val)
  rw [h.apply_mul_left_levi, h.apply_compact (t - s) k.2, mul_one, hadd, mul_inv]
  have h1 := FlatSection.leviPower_ne_zero (B := B) (t - s) m
  field_simp

theorem shift_shift (s t r : Fin B.length → ℂ) (f : inducedKFinite π s) :
    h.shift χ hχ hχmem t r (h.shift χ hχ hχmem s t f) = h.shift χ hχ hχmem s r f :=
  eq_of_kRestriction_eq χ hχ (by simp)

theorem shift_self (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    h.shift χ hχ hχmem s s f = f :=
  eq_of_kRestriction_eq χ hχ (by simp)

/-- The flat identifications commute with right translation by `K`. -/
theorem shift_inducedRep (s t : Fin B.length → ℂ) (k : Matrix.unitaryGroup (Fin N) F)
    (f : inducedKFinite π s) :
    h.shift χ hχ hχmem s t (inducedRep π s k f) =
      inducedRep π t k (h.shift χ hχ hχmem s t f) := by
  apply eq_of_kRestriction_eq χ hχ
  funext k'
  change h.toFun (t - s) k'.val * f.val (k'.val * Unitary.toUnits k) =
    h.toFun (t - s) (k'.val * Unitary.toUnits k) * f.val (k'.val * Unitary.toUnits k)
  rw [h.apply_compact _ k'.2, h.apply_compact _
    ((unitaryCompact F N).mul_mem k'.2
      (show Unitary.toUnits k ∈ unitaryCompact F N from k.2))]

/-- Restriction to `K` of the right derivative of a shifted function. -/
theorem kRestriction_inducedLie_shift (s t : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F)
    (f : inducedKFinite π s) (k : unitaryCompact F N) :
    kRestriction _ (inducedLie π t (1 ⊗ₜ X) (h.shift χ hχ hχmem s t f)) k =
      kRestriction _ (inducedLie π s (1 ⊗ₜ X) f) k +
        (∑ l, (t - s) l * rightDerivative (matrixModel F N) X (fun g => (h.L l g : ℂ)) k) *
          kRestriction _ f k := by
  simp only [kRestriction_apply]
  rw [inducedLie, inducedLie, kFiniteLie_one_tmul_apply_coe, kFiniteLie_one_tmul_apply_coe,
    shift_apply_coe, h.rightDerivative_flat _ f.2.1.1, h.apply_compact _ k.2, one_mul]

/-- The correction operators `Q_l(X) = h_{-e_l} ∘ R(X) ∘ h_{e_l} - R(X)` on `I(π, 0)`, where
`e_l` is the `l`-th unit vector of parameters. -/
def correction (l : Fin B.length) (X : Matrix (Fin N) (Fin N) F) :
    Module.End ℂ (inducedKFinite π 0) :=
  h.shift χ hχ hχmem (Pi.single l 1) 0 ∘ₗ inducedLie π (Pi.single l 1) (1 ⊗ₜ X) ∘ₗ
    h.shift χ hχ hχmem 0 (Pi.single l 1) - inducedLie π 0 (1 ⊗ₜ X)

theorem kRestriction_correction (l : Fin B.length) (X : Matrix (Fin N) (Fin N) F)
    (f : inducedKFinite π 0) (k : unitaryCompact F N) :
    kRestriction _ (h.correction χ hχ hχmem l X f) k =
      rightDerivative (matrixModel F N) X (fun g => (h.L l g : ℂ)) k * kRestriction _ f k := by
  rw [correction, LinearMap.sub_apply, map_sub, Pi.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, kRestriction_shift, kRestriction_inducedLie_shift, add_sub_cancel_left,
    sub_zero]
  congr 1
  simp [Pi.single_apply]

/-- Conjugating the right derivative on `I(π, t)` back to `I(π, 0)` by the flat identifications
gives `R(X) + ∑_l t_l Q_l(X)`, an affine function of `t`. -/
theorem shift_inducedLie_shift (t : Fin B.length → ℂ) (X : Matrix (Fin N) (Fin N) F)
    (f : inducedKFinite π 0) :
    h.shift χ hχ hχmem t 0 (inducedLie π t (1 ⊗ₜ X) (h.shift χ hχ hχmem 0 t f)) =
      inducedLie π 0 (1 ⊗ₜ X) f + ∑ l, t l • h.correction χ hχ hχmem l X f := by
  apply eq_of_kRestriction_eq χ hχ
  funext k
  rw [kRestriction_shift, kRestriction_inducedLie_shift, map_add, map_sum, Pi.add_apply,
    Finset.sum_apply, sub_zero, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, kRestriction_correction]
  ring

end FlatWeight

end Langlands.NormalizedIntertwining.Archimedean
