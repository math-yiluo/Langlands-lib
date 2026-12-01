import Langlands.JacquetLanglands.LocalCharacter
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Character.WeightedTest

/-! # Transport and twisting of local character values

A topological group isomorphism `e : H ≃ₜ* G` identifies the local character values of an
admissible representation `ρ` of `G` at `e h` with those of its pullback `ρ ∘ e` at `h`.
Twisting by a character `χ` with open kernel multiplies the local character value at `g` by
`χ g`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis

universe uG uH uV

section Transport

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Change of variables for the distribution character along a measure-preserving
topological group isomorphism. -/
theorem distribution_comp_continuousMulEquiv [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant]
    (e : H ≃ₜ* G) (he : MeasurePreserving e ν μ)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hpull : IsAdmissible (ρ.comp e.toMonoidHom)) (f : SchwartzBruhat H) :
    Character.distribution ν (ρ.comp e.toMonoidHom) hpull f =
      Character.distribution μ ρ hρ (Hecke.TestFunction.pullback e.symm.toHomeomorph f) := by
  rw [Character.distribution_apply, Character.distribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext v
  have heq :
      (Hecke.actionIntegrand ρ hρ.1
          (Hecke.TestFunction.pullback e.symm.toHomeomorph f) v).comp e he.measurable =
        Hecke.actionIntegrand (ρ.comp e.toMonoidHom) hpull.1 f v := by
    ext x
    change f (e.symm (e x)) • ρ (e x) v = f x • ρ (e x) v
    rw [e.symm_apply_apply]
  have h := AlgebraicIntegral.integral_comp_measurePreserving
    (Hecke.actionIntegrand ρ hρ.1 (Hecke.TestFunction.pullback e.symm.toHomeomorph f) v) e he
  rw [heq] at h
  exact h

/-- Local values of the distribution characters correspond under a measure-preserving
topological group isomorphism. -/
theorem hasLocalValue_comp_continuousMulEquiv_iff [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [ν.IsMulLeftInvariant]
    (e : H ≃ₜ* G) (he : MeasurePreserving e ν μ)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hpull : IsAdmissible (ρ.comp e.toMonoidHom)) (h : H) (c : ℂ) :
    HasLocalValue ν (Character.distribution ν (ρ.comp e.toMonoidHom) hpull) h c ↔
      HasLocalValue μ (Character.distribution μ ρ hρ) (e h) c := by
  have hint : ∀ φ : G → ℂ, ∫ x, φ (e x) ∂ν = ∫ y, φ y ∂μ := fun φ =>
    he.integral_comp e.toHomeomorph.measurableEmbedding φ
  constructor
  · rintro ⟨U, hU, hhU, hf⟩
    refine ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous, by simpa using hhU, ?_⟩
    intro f hsupp
    let f' : SchwartzBruhat H := Hecke.TestFunction.pullback e.toHomeomorph f
    have hsupp' : Function.support f' ⊆ U := by
      intro x hx
      have hx' : f (e x) ≠ 0 := hx
      have := hsupp hx'
      simpa using this
    have hval := hf f' hsupp'
    rw [distribution_comp_continuousMulEquiv μ ν e he ρ hρ hpull f'] at hval
    have hback : Hecke.TestFunction.pullback e.symm.toHomeomorph f' = f := by
      ext x
      change f (e (e.symm x)) = f x
      rw [e.apply_symm_apply]
    rw [hback] at hval
    rw [hval]
    congr 1
    exact hint f
  · rintro ⟨U, hU, hhU, hf⟩
    refine ⟨e ⁻¹' U, hU.preimage e.continuous, hhU, ?_⟩
    intro f hsupp
    let f' : SchwartzBruhat G := Hecke.TestFunction.pullback e.symm.toHomeomorph f
    have hsupp' : Function.support f' ⊆ U := by
      intro x hx
      have hx' : f (e.symm x) ≠ 0 := hx
      have := hsupp hx'
      simpa using this
    rw [distribution_comp_continuousMulEquiv μ ν e he ρ hρ hpull f, hf f' hsupp']
    congr 1
    have := hint (fun y => f (e.symm y))
    simp only [ContinuousMulEquiv.symm_apply_apply] at this
    exact this.symm

/-- Character values transport along topological group isomorphisms: the pullback
`ρ ∘ e` has the value `c` at `h` exactly when `ρ` has the value `c` at `e h`. -/
theorem hasCharacterValue_comp_continuousMulEquiv_iff (e : H ≃ₜ* G)
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hpull : IsAdmissible (ρ.comp e.toMonoidHom)) (h : H) (c : ℂ) :
    HasCharacterValue (ρ.comp e.toMonoidHom) hpull h c ↔ HasCharacterValue ρ hρ (e h) c := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  constructor
  · intro hv μ _
    let ν : Measure H := μ.map e.symm
    have hν : ν.IsHaarMeasure := e.symm.isHaarMeasure_map μ
    have he : MeasurePreserving e ν μ := by
      refine ⟨e.continuous.measurable, ?_⟩
      change Measure.map e (Measure.map e.symm μ) = μ
      have hm1 : Measurable (e : H → G) := e.continuous.measurable
      have hm2 : Measurable (e.symm : G → H) := e.symm.continuous.measurable
      rw [Measure.map_map hm1 hm2]
      have hid : (e ∘ e.symm : G → G) = id := by
        funext y
        exact e.apply_symm_apply y
      rw [hid, Measure.map_id]
    exact (hasLocalValue_comp_continuousMulEquiv_iff μ ν e he ρ hρ hpull h c).1 (hv ν)
  · intro hv ν _
    let μ : Measure G := ν.map e
    have hμ : μ.IsHaarMeasure := e.isHaarMeasure_map ν
    have he : MeasurePreserving e ν μ := ⟨e.continuous.measurable, rfl⟩
    exact (hasLocalValue_comp_continuousMulEquiv_iff μ ν e he ρ hρ hpull h c).2 (hv μ)

end Transport

section Twist

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Twisting by a character `χ` with open kernel multiplies a character value at `g` by
`χ g`: near `g` the character `χ` is constant with value `χ g`. -/
theorem HasCharacterValue.twist (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G))
    {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ} (htw : IsAdmissible (twist χ ρ))
    {g : G} {c : ℂ} (h : HasCharacterValue ρ hρ g c) :
    HasCharacterValue (twist χ ρ) htw g ((χ g : ℂ) * c) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hloc : IsLocallyConstant fun x : G => (χ x : ℂ) := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (χ.ker : Set G),
      hχ.preimage (continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
    · simp
    · have hy' : χ (x⁻¹ * y) = 1 := hy
      rw [map_mul, map_inv, inv_mul_eq_one] at hy'
      rw [hy']
  intro μ _
  obtain ⟨U, hU, hgU, hf⟩ := h μ
  let W : Set G := (fun y => g⁻¹ * y) ⁻¹' (χ.ker : Set G)
  have hW : IsOpen W := hχ.preimage (continuous_const.mul continuous_id)
  have hgW : g ∈ W := by
    change χ (g⁻¹ * g) = 1
    simp
  refine ⟨U ∩ W, hU.inter hW, ⟨hgU, hgW⟩, fun f hsupp => ?_⟩
  have hw : Character.weightedTest χ hloc f = (χ g : ℂ) • f := by
    apply Subtype.ext
    funext x
    change (χ x : ℂ) * f x = (χ g : ℂ) * f x
    by_cases hx : f x = 0
    · rw [hx, mul_zero, mul_zero]
    · have hxW : χ (g⁻¹ * x) = 1 := (hsupp hx).2
      rw [map_mul, map_inv, inv_mul_eq_one] at hxW
      rw [hxW]
  rw [Character.distribution_twist_weightedTest μ ρ hρ χ hloc htw f, hw, map_smul,
    hf f (hsupp.trans Set.inter_subset_left), smul_eq_mul, mul_assoc]

end Twist

end Langlands.JacquetLanglands
