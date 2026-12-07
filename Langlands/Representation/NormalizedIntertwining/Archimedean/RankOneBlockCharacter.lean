import Langlands.Representation.Archimedean.RealRankOneStandardModule
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor

/-!
# Character formulas for archimedean blocks of size one

The parameter intertwiner for a block of size one is surjective by irreducibility.
Its compact and infinitesimal intertwining identities determine the functions in
the target as multiples of the determinant character.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

private abbrev G (F : Type) [RCLike F] := Langlands.GeneralLinear 1 F
private abbrev M (F : Type) [RCLike F] := Matrix (Fin 1) (Fin 1) F

private theorem isUnit_smul_matrix {r : ℝ} (hr : r ≠ 0) {U : M F} (hU : IsUnit U) :
    IsUnit (r • U) := by
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hr).map (algebraMap ℝ (M F))).mul hU

private theorem rankOne_polar (g : G F) :
    ∃ (r : ℝ) (k : unitaryCompact F 1), 0 < r ∧ g.val = r • k.val.val := by
  let r := ‖g.val 0 0‖
  have hr : 0 < r := by
    change 0 < ‖g.val 0 0‖
    exact norm_pos_iff.mpr (by simpa [Matrix.det_fin_one] using
      (Matrix.GeneralLinearGroup.det g).ne_zero)
  let hU := isUnit_smul_matrix (inv_ne_zero hr.ne') (Units.isUnit g)
  let k := hU.unit
  have hk : k.val = r⁻¹ • g.val := hU.unit_spec
  have hkK : k ∈ unitaryCompact F 1 := by
    apply (mem_unitaryCompact_iff F 1 k).mpr
    have hnorm : ‖k.val 0 0‖ = 1 := by
      rw [hk, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ hr.ne'
    ext i j
    fin_cases i
    fin_cases j
    change (star k.val * k.val) 0 0 = (1 : M F) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq,
      RCLike.star_def, RCLike.conj_mul, hnorm, RCLike.ofReal_one, one_pow]
  refine ⟨r, ⟨k, hkK⟩, hr, ?_⟩
  change g.val = r • k.val
  rw [hk, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private theorem hasDerivAt_radial {f : G F → ℂ}
    (hf : ContMDiff (matrixModel F 1) 𝓘(ℝ, ℂ) ∞ f)
    {t : ℝ} (ht : t ≠ 0) {U : M F} {p : G F} (hp : p.val = t • U) :
    HasDerivAt (fun r : ℝ => unitsExtension f (r • U))
      (rightDerivative (matrixModel F 1) (t⁻¹ • (1 : M F)) f p) t := by
  rw [rightDerivative_eq_fderiv hf, hp, mul_smul_comm, mul_one, smul_smul,
    inv_mul_cancel₀ ht, one_smul]
  have hd : DifferentiableAt ℝ (unitsExtension f) (t • U) :=
    differentiableAt_unitsExtension hf (hp ▸ Units.isUnit p)
  simpa only [one_smul, Function.comp_def] using
    hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const U)

private theorem rankOne_ratio_eq {v w : G F → ℂ}
    (hv : ContMDiff (matrixModel F 1) 𝓘(ℝ, ℂ) ∞ v)
    (hw : ContMDiff (matrixModel F 1) 𝓘(ℝ, ℂ) ∞ w)
    (hv₀ : ∀ g, v g ≠ 0)
    (hK : ∀ k : unitaryCompact F 1, w k.val / v k.val = w 1 / v 1)
    (hLie : ∀ (X : M F) (g : G F),
      rightDerivative (matrixModel F 1) X w g * v g =
        w g * rightDerivative (matrixModel F 1) X v g)
    (g : G F) : w g / v g = w 1 / v 1 := by
  obtain ⟨r, k, hr, hg⟩ := rankOne_polar g
  let q := fun t : ℝ => unitsExtension w (t • k.val.val) / unitsExtension v (t • k.val.val)
  have hq : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt q 0 t := by
    intro t ht
    have ht₀ : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    let hU := isUnit_smul_matrix ht₀ (Units.isUnit k.val)
    let p : G F := hU.unit
    have hp : p.val = t • k.val.val := hU.unit_spec
    have hden : unitsExtension v (t • k.val.val) ≠ 0 := by
      rw [← hp, unitsExtension_val]
      exact hv₀ p
    convert (hasDerivAt_radial hw ht₀ hp).div (hasDerivAt_radial hv ht₀ hp) hden using 1
    rw [← hp, unitsExtension_val, unitsExtension_val, hLie, sub_self, zero_div]
  have hqeq := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht => (hq t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hq t ht).deriv) hr (show (0 : ℝ) < 1 from one_pos)
  change q r = q 1 at hqeq
  simp only [q, ← hg, one_smul, unitsExtension_val] at hqeq
  exact hqeq.trans (hK k)

private theorem rankOne_eval_formula_of_intertwiner {b : Block F 1}
    {V : Submodule ℂ (G F → ℂ)} {A : V →ₗ[ℂ] b.KFinite}
    (χ : G F →* ℂˣ)
    (hV : ∀ f : V, ContMDiff (matrixModel F 1) 𝓘(ℝ, ℂ) ∞ f.val)
    (hχ : ∀ (f : V) (g : G F), f.val g = (χ g : ℂ) * f.val 1)
    (hA : Function.Surjective A)
    (hK : ∀ (k : unitaryCompact F 1) (f : V),
      ∃ hf : Whittaker.rightTranslation ℂ (G F) k.val f.val ∈ V,
        A ⟨_, hf⟩ = b.gkRep ⟨k.val.val, k.2⟩ (A f))
    (hLie : ∀ (X : M F) (f : V),
      ∃ hf : rightDerivative (matrixModel F 1) X f.val ∈ V,
        A ⟨_, hf⟩ = b.gkLie (1 ⊗ₜ X) (A f))
    (w : b.KFinite) (g : G F) : w.val g = (χ g : ℂ) * w.val 1 := by
  obtain ⟨f, rfl⟩ := hA w
  by_cases hf₀ : f.val 1 = 0
  · have hf : f = 0 := Subtype.ext (funext fun p => by simp [hχ f p, hf₀])
    simp [hf]
  have hv : ∀ p : G F, f.val p ≠ 0 :=
    fun p => hχ f p ▸ mul_ne_zero (χ p).ne_zero hf₀
  have hcompact (k : unitaryCompact F 1) :
      (A f).val k.val / f.val k.val = (A f).val 1 / f.val 1 := by
    obtain ⟨hk, hAk⟩ := hK k f
    have hfk : (⟨_, hk⟩ : V) = (χ k.val : ℂ) • f := by
      apply Subtype.ext
      funext p
      change f.val (p * k.val) = (χ k.val : ℂ) * f.val p
      rw [hχ f (p * k.val), map_mul, Units.val_mul, hχ f p]
      ring
    rw [hfk, map_smul] at hAk
    have hcoe := congrArg Subtype.val hAk
    rw [Block.gkRep, kFiniteRep_apply_coe] at hcoe
    have hunit : Unitary.toUnits (⟨k.val.val, k.2⟩ : Matrix.unitaryGroup (Fin 1) F) = k.val :=
      Units.ext rfl
    rw [hunit] at hcoe
    have hh := congrFun hcoe 1
    change (χ k.val : ℂ) * (A f).val 1 = (A f).val (1 * k.val) at hh
    rw [one_mul] at hh
    rw [← hh, hχ f k.val, mul_div_mul_left _ _ (χ k.val).ne_zero]
  have hder (X : M F) (p : G F) :
      rightDerivative (matrixModel F 1) X (A f).val p * f.val p =
        (A f).val p * rightDerivative (matrixModel F 1) X f.val p := by
    obtain ⟨hX, hAX⟩ := hLie X f
    let c := rightDerivative (matrixModel F 1) X f.val 1 / f.val 1
    have hfX : (⟨_, hX⟩ : V) = c • f := by
      apply Subtype.ext
      funext q
      have h := hχ ⟨_, hX⟩ q
      change rightDerivative (matrixModel F 1) X f.val q =
        (χ q : ℂ) * rightDerivative (matrixModel F 1) X f.val 1 at h
      change rightDerivative (matrixModel F 1) X f.val q = c * f.val q
      rw [h, hχ f q]
      dsimp [c]
      field_simp
    have hd := congrFun (congrArg Subtype.val hfX) p
    change rightDerivative (matrixModel F 1) X f.val p = c * f.val p at hd
    rw [hfX, map_smul] at hAX
    have hcoe := congrArg Subtype.val hAX
    rw [Block.gkLie, kFiniteLie_one_tmul_apply_coe] at hcoe
    have hp := congrFun hcoe p
    change c * (A f).val p = _ at hp
    rw [← hp, hd]
    ring
  have h := rankOne_ratio_eq (hV f) (b.smooth _ (A f).2.1) hv hcompact hder g
  have hh := (div_eq_div_iff (hv g) hf₀).mp h
  rw [hχ f g, ← mul_assoc, mul_comm ((A f).val 1)] at hh
  exact mul_right_cancel₀ hf₀ hh

/-- In a real block with a rank-one character parameter, every compact-finite
function is a scalar multiple of the corresponding determinant character. -/
theorem realRankOneBlock_eval {b : Block ℝ 1} {d : RealCharacterData}
    (hirr : b.IsIrreducibleAdmissible) (hd : IsRealLanglandsParameter b [.character d])
    (f : b.KFinite) (g : Langlands.GeneralLinear 1 ℝ) :
    f.val g = (d.character (Matrix.GeneralLinearGroup.det g) : ℂ) * f.val 1 := by
  obtain ⟨A, hA₀, hA⟩ := hd.2.2.2
  exact rankOne_eval_formula_of_intertwiner (V := RealRankOneStandardModule.KF d)
    (d.character.toMonoidHom.comp Matrix.GeneralLinearGroup.det)
    (fun v => v.2.1.1.1) (fun v => RealRankOneStandardModule.eval_formula d v.2.1.1)
    (hA.surjective hirr.1 hA₀) hA.1 hA.2 f g

private theorem complexRankOneStandard_eval (d : ComplexCharacterData)
    {f : G ℂ → ℂ} (hf : f ∈ complexStandardModule 1 [d]) (g : G ℂ) :
    f g = (d.character (Matrix.GeneralLinearGroup.det g) : ℂ) * f 1 := by
  let a := fun _ : Fin 1 => Matrix.GeneralLinearGroup.det g
  have hdiag : (Iwasawa.diagonalUnits a : G ℂ) = g := by
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    simp [a, Iwasawa.diagonalUnits_val]
  simpa [hdiag, principalSeriesCharacter, complexPositionCharacter, a] using hf.2 a 1 1

/-- In a complex block with a single character parameter, every compact-finite
function is a scalar multiple of the corresponding determinant character. -/
theorem complexRankOneBlock_eval {b : Block ℂ 1} {d : ComplexCharacterData}
    (hirr : b.IsIrreducibleAdmissible) (hd : IsComplexLanglandsParameter b [d])
    (f : b.KFinite) (g : Langlands.GeneralLinear 1 ℂ) :
    f.val g = (d.character (Matrix.GeneralLinearGroup.det g) : ℂ) * f.val 1 := by
  obtain ⟨A, hA₀, hA⟩ := hd.2.2
  exact rankOne_eval_formula_of_intertwiner
    (V := kFiniteFunctions (complexStandardModule 1 [d]) (unitaryCompact ℂ 1))
    (d.character.toMonoidHom.comp Matrix.GeneralLinearGroup.det)
    (fun v => v.2.1.1) (fun v => complexRankOneStandard_eval d v.2.1)
    (surjective_of_isComplexStandardIntertwining 1 hirr.1 hA hA₀) hA.1 hA.2 f g

end Langlands.NormalizedIntertwining.Archimedean
