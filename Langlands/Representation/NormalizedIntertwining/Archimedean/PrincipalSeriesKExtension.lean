import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.Archimedean.PrincipalSeriesExtension
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesExtension

/-!
# Extension of functions on `K` to the principal series

A continuous `K`-finite function on `K = O(n)` or `U(n)` that transforms under the diagonal
matrices of `K` by the principal-series character of continuous characters `χ_l` of `Fˣ` is the
restriction to `K` of a `K`-finite function of the smooth principal series of the `χ_l`. The
module states this uniformly in `F` and derives it for `F = ℝ` and `F = ℂ` from the extension
theorems of the modules `PrincipalSeriesExtension` and `ComplexPrincipalSeriesExtension`. See the
paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

/-- Extension from `K` over `F`: for continuous characters `χ_l` of `Fˣ`, every continuous function
`φ` on `K = U_n(F)` whose right translates span a finite-dimensional space and which satisfies
`φ(t κ) = principalSeriesCharacter F n χ a · φ(κ)` for the diagonal matrices `t = diag(a)` of `K`
is the restriction to `K` of a `K`-finite function of `principalSeries F n χ`. -/
def KExtensionFor (F : Type) [RCLike F] : Prop :=
  ∀ (n : ℕ) (χ : ℕ → Fˣ → ℂ),
    (∀ l, Continuous (χ l) ∧ χ l 1 = 1 ∧ ∀ x y, χ l (x * y) = χ l x * χ l y) →
    ∀ φ : Matrix.unitaryGroup (Fin n) F → ℂ, Continuous φ →
      FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun k : Matrix.unitaryGroup (Fin n) F => fun x => φ (x * k))) →
      (∀ (a : Fin n → Fˣ) (t : Matrix.unitaryGroup (Fin n) F),
        (t : Matrix (Fin n) (Fin n) F) = Matrix.diagonal (fun i => (a i : F)) →
        ∀ κ, φ (t * κ) = principalSeriesCharacter F n χ a * φ κ) →
      ∃ f ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
        ∀ κ : Matrix.unitaryGroup (Fin n) F, f (Unitary.toUnits κ) = φ κ

/-- A continuous character of `ℝˣ` is `χ(x) = χ(sgn x) |x|^e` for some `e`. -/
theorem exists_eq_signUnit_mul (η : ℝˣ → ℂ) (hc : Continuous η) (h1 : η 1 = 1)
    (hmul : ∀ x y, η (x * y) = η x * η y) :
    ∃ e : ℂ, ∀ x : ℝˣ, η x = η (GramFormula.signUnit x) * ((|(x : ℝ)| : ℝ) : ℂ) ^ e := by
  obtain ⟨p, c, hpc⟩ :=
    exists_realCharacterParameters (GLOneBlock.toContinuousCharacter η hc h1 hmul)
  refine ⟨c, fun x => ?_⟩
  have hx := hpc x
  have hs := hpc (GramFormula.signUnit x)
  rw [GLOneBlock.toContinuousCharacter_apply] at hx hs
  rw [hx, hs, GramFormula.signUnit_div_abs, GramFormula.abs_signUnit]
  simp

/-- Extension from `K` over `ℝ`. -/
theorem kExtension_real : KExtensionFor ℝ := by
  intro n χ hχ φ hφc hfin hφM
  choose e he using fun l => exists_eq_signUnit_mul (χ l) (hχ l).1 (hχ l).2.1 (hχ l).2.2
  have hM : ∀ (a : Fin n → ℝˣ) (κ : Matrix.unitaryGroup (Fin n) ℝ),
      φ (PrincipalSeriesExtension.signDiagonal (fun i => (a i : ℝ)) * κ) =
        principalSeriesCharacter ℝ n χ (fun i => GramFormula.signUnit (a i)) * φ κ := by
    intro a κ
    refine hφM _ _ ?_ κ
    change Matrix.diagonal (fun i => GramFormula.signReal (a i : ℝ)) = _
    congr 1
    funext i
    rw [GramFormula.signUnit_val]
  exact ⟨_, PrincipalSeriesExtension.extension_mem_kFiniteFunctions e he hφc hfin hM,
    PrincipalSeriesExtension.extension_unitary _ φ⟩

/-- A continuous character of `ℂˣ` is `χ(z) = χ(z/|z|) (|z|²)^e` for some `e`. -/
theorem exists_eq_phaseUnit_mul (η : ℂˣ → ℂ) (hc : Continuous η) (h1 : η 1 = 1)
    (hmul : ∀ x y, η (x * y) = η x * η y) :
    ∃ e : ℂ, ∀ z : ℂˣ,
      η z = η (ComplexGramFormula.phaseUnit z) * ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ e := by
  obtain ⟨w, c, hwc⟩ :=
    exists_complexCharacterParameters (GLOneBlock.toContinuousCharacter η hc h1 hmul)
  refine ⟨c, fun z => ?_⟩
  have hz := hwc z
  have hp := hwc (ComplexGramFormula.phaseUnit z)
  rw [GLOneBlock.toContinuousCharacter_apply] at hz hp
  have hn : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  have hpn : ‖((ComplexGramFormula.phaseUnit z : ℂˣ) : ℂ)‖ = 1 := by
    rw [ComplexGramFormula.phaseUnit_val, norm_div, Complex.norm_real, norm_norm,
      div_self hn.ne']
  have hpow : ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ (2 * c) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ c := by
    have h0 : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
    have h0' : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hn 2).ne'
    rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0',
      ← Complex.ofReal_log hn.le, ← Complex.ofReal_log (pow_pos hn 2).le, Real.log_pow]
    push_cast
    ring_nf
  rw [hz, hp, hpn, ComplexGramFormula.phaseUnit_val, Complex.ofReal_one, div_one,
    Complex.one_cpow, mul_one, hpow]

/-- Extension from `K` over `ℂ`. -/
theorem kExtension_complex : KExtensionFor ℂ := by
  intro n χ hχ φ hφc hfin hφM
  choose e he using fun l => exists_eq_phaseUnit_mul (χ l) (hχ l).1 (hχ l).2.1 (hχ l).2.2
  have hM : ∀ (a : Fin n → ℂˣ) (κ : Matrix.unitaryGroup (Fin n) ℂ),
      φ (ComplexPrincipalSeriesExtension.phaseMatrix a * κ) =
        principalSeriesCharacter ℂ n χ (fun i => ComplexGramFormula.phaseUnit (a i)) * φ κ :=
    fun a κ => hφM _ _ (ComplexPrincipalSeriesExtension.phaseMatrix_val a) κ
  exact ⟨_, ComplexPrincipalSeriesExtension.extension_mem_kFiniteFunctions e he hφc hfin hM,
    ComplexPrincipalSeriesExtension.extension_unitary _ φ⟩

end Langlands.NormalizedIntertwining.Archimedean
