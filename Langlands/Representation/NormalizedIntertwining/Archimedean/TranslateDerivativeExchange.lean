import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.Archimedean.PrincipalSeriesStability

/-!
# Exchanging right derivatives with the translation parameter

For `F = ℝ` or `ℂ`, a smooth function `h` on `GL_N(F)` and a word `D` of directions, consider the
function of two variables `Θ(y, z) = (R(D) R(z) h)(y)`. This module shows that `Θ` is the
restriction of a smooth function on pairs of invertible matrices, and that differentiating `Θ`
in the translation parameter `z` along `Y` gives the same function built from `R(Y) h`:
`R(Y)_z (R(D) R(z) h)(y) = (R(D) R(z) R(Y) h)(y)`. The proof is an induction on `D` using the
symmetry of second derivatives in matrix coordinates. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] {N : ℕ}

theorem isOpen_unitPairs :
    IsOpen ({y : Matrix (Fin N) (Fin N) F | IsUnit y} ×ˢ
      {y : Matrix (Fin N) (Fin N) F | IsUnit y}) :=
  isOpen_setOf_isUnit_matrix.prod isOpen_setOf_isUnit_matrix

/-- Right derivatives in the first variable of a smooth function of two matrices. -/
theorem rightDerivative_fst_eq_fderiv {Φ : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ ({y | IsUnit y} ×ˢ {y | IsUnit y}))
    (X : Matrix (Fin N) (Fin N) F) (y z : Langlands.GeneralLinear N F) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
        (fun y' : Langlands.GeneralLinear N F =>
          Φ ((y' : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))) ∧
      rightDerivative (matrixModel F N) X
          (fun y' : Langlands.GeneralLinear N F =>
            Φ ((y' : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))) y =
        fderiv ℝ Φ ((y : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))
          ((y : Matrix (Fin N) (Fin N) F) * X, 0) := by
  set ψ : Matrix (Fin N) (Fin N) F → ℂ := fun A => Φ (A, (z : Matrix (Fin N) (Fin N) F)) with hψ
  have hψc : ContDiffOn ℝ ∞ ψ {y | IsUnit y} :=
    hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun A hA => ⟨hA, Units.isUnit z⟩)
  have hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (fun y' : Langlands.GeneralLinear N F =>
        Φ ((y' : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))) :=
    contMDiff_of_contDiffOn hψc fun _ => rfl
  refine ⟨hsm, ?_⟩
  rw [rightDerivative_eq_fderiv hsm]
  have hev : unitsExtension (fun y' : Langlands.GeneralLinear N F =>
      Φ ((y' : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))) =ᶠ[nhds
        (y : Matrix (Fin N) (Fin N) F)] ψ := by
    filter_upwards [isOpen_setOf_isUnit_matrix.mem_nhds (Units.isUnit y)] with A hA
    obtain ⟨u, rfl⟩ := hA
    rw [unitsExtension_val]
  rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ Φ ((y : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F)) :=
    (hΦ.differentiableOn (by simp)).differentiableAt
      (isOpen_unitPairs.mem_nhds ⟨Units.isUnit y, Units.isUnit z⟩)
  have h2 : HasFDerivAt ψ ((fderiv ℝ Φ ((y : Matrix (Fin N) (Fin N) F),
      (z : Matrix (Fin N) (Fin N) F))).comp
        (ContinuousLinearMap.inl ℝ (Matrix (Fin N) (Fin N) F) (Matrix (Fin N) (Fin N) F)))
      (y : Matrix (Fin N) (Fin N) F) :=
    hd.hasFDerivAt.comp (y : Matrix (Fin N) (Fin N) F)
      (hasFDerivAt_prodMk_left (y : Matrix (Fin N) (Fin N) F) (z : Matrix (Fin N) (Fin N) F))
  rw [h2.fderiv]
  rfl

/-- Right derivatives in the second variable of a smooth function of two matrices. -/
theorem rightDerivative_snd_eq_fderiv {Φ : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ ({y | IsUnit y} ×ˢ {y | IsUnit y}))
    (Y : Matrix (Fin N) (Fin N) F) (y z : Langlands.GeneralLinear N F) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
        (fun z' : Langlands.GeneralLinear N F =>
          Φ ((y : Matrix (Fin N) (Fin N) F), (z' : Matrix (Fin N) (Fin N) F))) ∧
      rightDerivative (matrixModel F N) Y
          (fun z' : Langlands.GeneralLinear N F =>
            Φ ((y : Matrix (Fin N) (Fin N) F), (z' : Matrix (Fin N) (Fin N) F))) z =
        fderiv ℝ Φ ((y : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))
          (0, (z : Matrix (Fin N) (Fin N) F) * Y) := by
  set ψ : Matrix (Fin N) (Fin N) F → ℂ := fun B => Φ ((y : Matrix (Fin N) (Fin N) F), B) with hψ
  have hψc : ContDiffOn ℝ ∞ ψ {y | IsUnit y} :=
    hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun B hB => ⟨Units.isUnit y, hB⟩)
  have hsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (fun z' : Langlands.GeneralLinear N F =>
        Φ ((y : Matrix (Fin N) (Fin N) F), (z' : Matrix (Fin N) (Fin N) F))) :=
    contMDiff_of_contDiffOn hψc fun _ => rfl
  refine ⟨hsm, ?_⟩
  rw [rightDerivative_eq_fderiv hsm]
  have hev : unitsExtension (fun z' : Langlands.GeneralLinear N F =>
      Φ ((y : Matrix (Fin N) (Fin N) F), (z' : Matrix (Fin N) (Fin N) F))) =ᶠ[nhds
        (z : Matrix (Fin N) (Fin N) F)] ψ := by
    filter_upwards [isOpen_setOf_isUnit_matrix.mem_nhds (Units.isUnit z)] with A hA
    obtain ⟨u, rfl⟩ := hA
    rw [unitsExtension_val]
  rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ Φ ((y : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F)) :=
    (hΦ.differentiableOn (by simp)).differentiableAt
      (isOpen_unitPairs.mem_nhds ⟨Units.isUnit y, Units.isUnit z⟩)
  have h2 : HasFDerivAt ψ ((fderiv ℝ Φ ((y : Matrix (Fin N) (Fin N) F),
      (z : Matrix (Fin N) (Fin N) F))).comp
        (ContinuousLinearMap.inr ℝ (Matrix (Fin N) (Fin N) F) (Matrix (Fin N) (Fin N) F)))
      (z : Matrix (Fin N) (Fin N) F) :=
    hd.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  rw [h2.fderiv]
  rfl

/-- The derivative in the first variable along `X` of a smooth function of two matrices is
smooth. -/
theorem contDiffOn_fderiv_fst {Φ : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ ({y | IsUnit y} ×ˢ {y | IsUnit y})) (X : Matrix (Fin N) (Fin N) F) :
    ContDiffOn ℝ ∞ (fun p : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
      fderiv ℝ Φ p (p.1 * X, 0)) ({y | IsUnit y} ×ˢ {y | IsUnit y}) :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_unitPairs).mp hΦ).2.clm_apply
    ((contDiff_fst.mul contDiff_const).prodMk contDiff_const).contDiffOn

/-- The derivative in the second variable along `Y` of a smooth function of two matrices is
smooth. -/
theorem contDiffOn_fderiv_snd {Φ : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ ({y | IsUnit y} ×ˢ {y | IsUnit y})) (Y : Matrix (Fin N) (Fin N) F) :
    ContDiffOn ℝ ∞ (fun p : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
      fderiv ℝ Φ p (0, p.2 * Y)) ({y | IsUnit y} ×ˢ {y | IsUnit y}) :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_unitPairs).mp hΦ).2.clm_apply
    (contDiff_const.prodMk (contDiff_snd.mul contDiff_const)).contDiffOn

/-- Mixed derivatives in the two variables commute. -/
theorem fderiv_fderiv_fst_snd_comm
    {Φ : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ ({y | IsUnit y} ×ˢ {y | IsUnit y})) (X Y : Matrix (Fin N) (Fin N) F)
    {p : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F}
    (hp : p ∈ ({y | IsUnit y} ×ˢ {y | IsUnit y} :
      Set (Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F))) :
    fderiv ℝ (fun q : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
        fderiv ℝ Φ q (q.1 * X, 0)) p (0, p.2 * Y) =
      fderiv ℝ (fun q : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
        fderiv ℝ Φ q (0, q.2 * Y)) p (p.1 * X, 0) := by
  have hat : ContDiffAt ℝ ∞ Φ p := hΦ.contDiffAt (isOpen_unitPairs.mem_nhds hp)
  have hc : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) p) p :=
    ((hat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hL1 : HasFDerivAt (fun q : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
      ((q.1 * X, (0 : Matrix (Fin N) (Fin N) F)) :
        Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F))
      ((((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) F)).flip X).comp
        (ContinuousLinearMap.fst ℝ (Matrix (Fin N) (Fin N) F) (Matrix (Fin N) (Fin N) F))).prod 0)
      p :=
    (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) F)).flip X).comp
      (ContinuousLinearMap.fst ℝ (Matrix (Fin N) (Fin N) F) (Matrix (Fin N) (Fin N) F))).hasFDerivAt.prodMk
      (hasFDerivAt_const _ _)
  have hL2 : HasFDerivAt (fun q : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
      (((0 : Matrix (Fin N) (Fin N) F), q.2 * Y) :
        Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F))
      ((0 : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F →L[ℝ]
        Matrix (Fin N) (Fin N) F).prod
        (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) F)).flip Y).comp
          (ContinuousLinearMap.snd ℝ (Matrix (Fin N) (Fin N) F) (Matrix (Fin N) (Fin N) F))))
      p :=
    (hasFDerivAt_const _ _).prodMk
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) F)).flip Y).comp
        (ContinuousLinearMap.snd ℝ (Matrix (Fin N) (Fin N) F) (Matrix (Fin N) (Fin N) F))).hasFDerivAt
  rw [(hc.clm_apply hL1).fderiv, (hc.clm_apply hL2).fderiv]
  have hsymm := hat.isSymmSndFDerivAt (by simp)
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  congr 1
  exact hsymm _ _

/-- The exchange of right derivatives with the translation parameter. For a smooth `h` and a word
`D`, the function `(y, z) ↦ (R(D) R(z) h)(y)` agrees on `GL_N(F) × GL_N(F)` with a smooth function
on pairs of invertible matrices, and its right derivative in `z` along `Y` is
`(y, z) ↦ (R(D) R(z) R(Y) h)(y)`. -/
theorem translateDerivative_exchange :
    ∀ (D : List (Matrix (Fin N) (Fin N) F)) {h : Langlands.GeneralLinear N F → ℂ},
      ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h →
      (∃ Φ : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F → ℂ,
        ContDiffOn ℝ ∞ Φ ({y | IsUnit y} ×ˢ {y | IsUnit y}) ∧
        ∀ y z : Langlands.GeneralLinear N F,
          iteratedRightDerivative F D
            (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z h) y =
          Φ ((y : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))) ∧
      ∀ (Y : Matrix (Fin N) (Fin N) F) (y z : Langlands.GeneralLinear N F),
        rightDerivative (matrixModel F N) Y
          (fun z' => iteratedRightDerivative F D
            (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z' h) y) z =
        iteratedRightDerivative F D
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z
            (rightDerivative (matrixModel F N) Y h)) y
  | [], h, hh => by
    refine ⟨⟨fun p => unitsExtension h (p.1 * p.2), ?_, fun y z => ?_⟩, fun Y y z => ?_⟩
    · exact (contDiffOn_unitsExtension hh).comp (contDiff_fst.mul contDiff_snd).contDiffOn
        (fun p hp => hp.1.mul hp.2)
    · change h (y * z) = unitsExtension h ((y : Matrix (Fin N) (Fin N) F) * z)
      rw [← Units.val_mul, unitsExtension_val]
    · change rightDerivative (matrixModel F N) Y (fun z' => h (y * z')) z =
        rightDerivative (matrixModel F N) Y h (y * z)
      unfold rightDerivative
      refine congrArg (fun f => mfderiv (matrixModel F N) 𝓘(ℝ, ℂ) f 1 Y) ?_
      funext w
      exact congrArg h (mul_assoc y z w).symm
  | X :: D, h, hh => by
    obtain ⟨⟨Φ, hΦ, hΦv⟩, hder⟩ := translateDerivative_exchange D hh
    have hfun : ∀ z : Langlands.GeneralLinear N F, iteratedRightDerivative F D
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z h) =
        fun y' : Langlands.GeneralLinear N F =>
          Φ ((y' : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F)) :=
      fun z => funext fun y' => hΦv y' z
    have hval : ∀ y z : Langlands.GeneralLinear N F, iteratedRightDerivative F (X :: D)
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z h) y =
        fderiv ℝ Φ ((y : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F))
          ((y : Matrix (Fin N) (Fin N) F) * X, 0) := by
      intro y z
      change rightDerivative (matrixModel F N) X (iteratedRightDerivative F D
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z h)) y = _
      rw [hfun z]
      exact (rightDerivative_fst_eq_fderiv hΦ X y z).2
    refine ⟨⟨fun p => fderiv ℝ Φ p (p.1 * X, 0), contDiffOn_fderiv_fst hΦ X, hval⟩,
      fun Y y z => ?_⟩
    have hl : (fun z' => iteratedRightDerivative F (X :: D)
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z' h) y) =
        fun z' : Langlands.GeneralLinear N F =>
          (fun p : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
            fderiv ℝ Φ p (p.1 * X, 0))
            ((y : Matrix (Fin N) (Fin N) F), (z' : Matrix (Fin N) (Fin N) F)) :=
      funext fun z' => hval y z'
    rw [hl, (rightDerivative_snd_eq_fderiv (contDiffOn_fderiv_fst hΦ X) Y y z).2,
      fderiv_fderiv_fst_snd_comm hΦ X Y
        (p := ((y : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F)))
        ⟨Units.isUnit y, Units.isUnit z⟩]
    have hr : iteratedRightDerivative F D
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z
          (rightDerivative (matrixModel F N) Y h)) =
        fun y' : Langlands.GeneralLinear N F =>
          (fun p : Matrix (Fin N) (Fin N) F × Matrix (Fin N) (Fin N) F =>
            fderiv ℝ Φ p (0, p.2 * Y))
            ((y' : Matrix (Fin N) (Fin N) F), (z : Matrix (Fin N) (Fin N) F)) := by
      funext y'
      have hy' : (fun z' => iteratedRightDerivative F D
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z' h) y') =
          fun z' : Langlands.GeneralLinear N F =>
            Φ ((y' : Matrix (Fin N) (Fin N) F), (z' : Matrix (Fin N) (Fin N) F)) :=
        funext fun z' => hΦv y' z'
      rw [← hder Y y' z, hy']
      exact (rightDerivative_snd_eq_fderiv hΦ Y y' z).2
    change _ = rightDerivative (matrixModel F N) X (iteratedRightDerivative F D
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z
        (rightDerivative (matrixModel F N) Y h))) y
    rw [hr]
    exact ((rightDerivative_fst_eq_fderiv (contDiffOn_fderiv_snd hΦ Y) X y z).2).symm

/-- For fixed `y`, the function `z ↦ (R(D) R(z) h)(y)` is smooth. -/
theorem contMDiff_iteratedRightDerivative_translate (D : List (Matrix (Fin N) (Fin N) F))
    {h : Langlands.GeneralLinear N F → ℂ} (hh : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ h)
    (y : Langlands.GeneralLinear N F) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun z => iteratedRightDerivative F D
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) z h) y) := by
  obtain ⟨⟨Φ, hΦ, hΦv⟩, -⟩ := translateDerivative_exchange D hh
  have h1 := (rightDerivative_snd_eq_fderiv hΦ 0 y 1).1
  convert h1 using 1
  funext z
  exact hΦv y z

end Langlands.NormalizedIntertwining.Archimedean
