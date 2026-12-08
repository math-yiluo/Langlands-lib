import Langlands.BaseChange.TwistedCharacter.Saturation

/-! # Conjugation of scalar-twisted local characters

Pullback by conjugation multiplies the twisted distribution by the scalar
in the intertwining law and the Haar modular factor. The modular factor
cancels in the local value, which vanishes when a centralizing element
has nontrivial scalar. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ}
  {χ : G →* ℂˣ} {A : Module.End ℂ V}

/-- The pullback by `y ↦ x * y * x⁻¹` has scalar `χ x` in addition to the Haar
modular factor in the twisted trace. -/
theorem twistedDistribution_kappaConjugation
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {x : G} (hAx : ρ x ∘ₗ A = (χ x : ℂ) • (A ∘ₗ ρ x)) (f : SchwartzBruhat G) :
    twistedDistribution μ ρ hρ A
        (Hecke.TestFunction.pullback (twistedConjugationHomeomorph (MonoidHom.id G) x) f) =
      ((Distribution.renardModular x : ℝ) : ℂ) * ((χ x : ℂ) *
        twistedDistribution μ ρ hρ A f) := by
  let e := twistedConjugationHomeomorph (MonoidHom.id G) x
  let E : V ≃ₗ[ℂ] V :=
    { ρ x⁻¹ with
      invFun := ρ x
      left_inv := ρ.self_inv_apply x
      right_inv := ρ.inv_self_apply x }
  let T := Character.finiteRankIntegratedAction μ ρ hρ f
  let T' := Character.finiteRankIntegratedAction μ ρ hρ (Hecke.TestFunction.pullback e f)
  have he : (⟨T'.val.comp A, T'.property.comp_right A⟩ : finiteRankEnd V) =
      (((Distribution.renardModular x : ℝ) : ℂ) * (χ x : ℂ)) •
        FiniteRankEnd.conjugate E ⟨T.val.comp A, T.property.comp_right A⟩ := by
    apply Subtype.ext
    ext v
    change Hecke.integratedAction μ ρ hρ.1 (Hecke.TestFunction.pullback e f) (A v) =
      (((Distribution.renardModular x : ℝ) : ℂ) * (χ x : ℂ)) •
        ρ x⁻¹ (Hecke.integratedAction μ ρ hρ.1 f (A (ρ x v)))
    rw [integratedAction_twistedConjugation μ ρ hρ (MonoidHom.id G)]
    change ((Distribution.renardModular x : ℝ) : ℂ) •
        ρ x⁻¹ (Hecke.integratedAction μ ρ hρ.1 f (ρ x (A v))) = _
    have hv : ρ x (A v) = (χ x : ℂ) • A (ρ x v) := LinearMap.congr_fun hAx v
    rw [hv, map_smul, map_smul, smul_smul]
  rw [twistedDistribution_apply, twistedDistribution_apply]
  change FiniteRankEnd.trace (⟨T'.val.comp A, T'.property.comp_right A⟩ : finiteRankEnd V) = _
  rw [he, map_smul, FiniteRankEnd.trace_conjugate, smul_eq_mul, mul_assoc]

/-- Conjugating the point by `x` multiplies its local value by `(χ x)⁻¹`. -/
theorem HasTwistedCharacterValue.kappaConj
    {g : G} {c : ℂ} (h : HasTwistedCharacterValue ρ hρ A g c)
    {x : G} (hAx : ρ x ∘ₗ A = (χ x : ℂ) • (A ∘ₗ ρ x)) :
    HasTwistedCharacterValue ρ hρ A (x * g * x⁻¹) (↑((χ x)⁻¹) * c) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  intro μ _
  obtain ⟨U, hU, hg, hf⟩ := h μ
  let e := twistedConjugationHomeomorph (MonoidHom.id G) x
  refine ⟨e '' U, e.isOpenMap _ hU, ⟨g, hg, rfl⟩, fun f hsupp => ?_⟩
  have hpull : Function.support (Hecke.TestFunction.pullback e f) ⊆ U := by
    intro y hy
    have hy' : e y ∈ Function.support f := hy
    obtain ⟨z, hz, heq⟩ := hsupp hy'
    exact e.injective heq ▸ hz
  let d : ℂ := ((Distribution.renardModular x : ℝ) : ℂ)
  have hintegral : (∫ y, Hecke.TestFunction.pullback e f y ∂μ) =
      d * ∫ y, f y ∂μ := by
    have ht := (Distribution.RenardModular.translation G μ).2 f x x
    rw [Distribution.ofMeasure_apply] at ht
    exact ht
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.2 (by
    exact_mod_cast ((Distribution.RenardModular.regularity G).1 x).ne')
  have heq := hf _ hpull
  change twistedDistribution μ ρ hρ A (Hecke.TestFunction.pullback e f) = _ at heq
  rw [twistedDistribution_kappaConjugation μ (hρ := hρ) hAx, hintegral,
    mul_left_comm c] at heq
  have hscalar := mul_left_cancel₀ hd heq
  calc
    _ = (↑((χ x)⁻¹) : ℂ) * ((χ x : ℂ) * twistedDistribution μ ρ hρ A f) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = _ := by rw [hscalar, ← mul_assoc]

/-- A given local value vanishes when a centralizing element is outside `χ.ker`. -/
theorem HasTwistedCharacterValue.eq_zero_of_commute_not_mem_ker
    {g : G} {c : ℂ} (h : HasTwistedCharacterValue ρ hρ A g c)
    {x : G} (hAx : ρ x ∘ₗ A = (χ x : ℂ) • (A ∘ₗ ρ x))
    (hx : Commute x g) (hxχ : x ∉ χ.ker) : c = 0 := by
  have hconj := h.kappaConj hAx
  have hfix : x * g * x⁻¹ = g := by rw [hx.eq, mul_inv_cancel_right]
  rw [hfix] at hconj
  have hc := (h.unique hconj).symm
  have hnon : (↑((χ x)⁻¹) : ℂ) - 1 ≠ 0 := by
    intro heq
    have hu : (χ x)⁻¹ = 1 := Units.ext (sub_eq_zero.mp heq)
    exact hxχ (inv_eq_one.mp hu)
  have hz : ((↑((χ x)⁻¹) : ℂ) - 1) * c = 0 := by rw [sub_mul, one_mul, hc, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left hnon

/-- A given local value at an element outside the scalar character kernel is zero. -/
theorem HasTwistedCharacterValue.eq_zero_of_not_mem_ker
    {g : G} {c : ℂ} (h : HasTwistedCharacterValue ρ hρ A g c)
    (hAg : ρ g ∘ₗ A = (χ g : ℂ) • (A ∘ₗ ρ g)) (hg : g ∉ χ.ker) : c = 0 :=
  h.eq_zero_of_commute_not_mem_ker hAg (Commute.refl g) hg

/-- Local scalar-twisted character covariance and vanishing at a point whose
centralizer has nontrivial scalar character. -/
def KappaCharacterCovarianceStatement (ρ : Representation ℂ G V) (χ : G →* ℂˣ) : Prop :=
  ∀ (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (_hA : ∀ x, ρ x ∘ₗ A = (χ x : ℂ) • (A ∘ₗ ρ x))
    {g : G} {c : ℂ}, HasTwistedCharacterValue ρ hρ A g c →
    (∀ x : G, HasTwistedCharacterValue ρ hρ A (x * g * x⁻¹) (↑((χ x)⁻¹) * c)) ∧
    (∀ x : G, Commute x g → x ∉ χ.ker → c = 0)

theorem kappaCharacterCovariance : KappaCharacterCovarianceStatement ρ χ := by
  intro hρ A hA g c h
  exact ⟨fun x => h.kappaConj (hA x),
    fun x => h.eq_zero_of_commute_not_mem_ker (hA x)⟩

end Langlands.BaseChange
