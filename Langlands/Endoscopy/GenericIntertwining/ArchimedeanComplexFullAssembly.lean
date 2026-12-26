import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexEvenAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFullLevi
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalParameterCompatibility

/-! # Outer orbits for parameters of complex full orthogonal Levi groups

The reflection of the inducing representation and that of the parameter
both fix all labelled GL blocks and reflect just the residual SO factor.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
  Langlands.RealReductive MeasureTheory ArchimedeanGLFactor EvenOrthogonal.MatrixModel
  Langlands.Shimura Langlands.Archimedean SmoothModel
open scoped _root_.Matrix _root_.InnerProductSpace

universe w

/-- The last sign change of the dual torus is represented by the middle swap. -/
theorem signedPerm_lastSign (m : ℕ) :
    signedPerm .sp 1 (lastSign m) = Equiv.swap (mid m) (mid' m) := by
  have h (i : Fin (m + 1)) : signedPerm .sp 1 (lastSign m) (row .sp i) =
      Equiv.swap (mid m) (mid' m) (row .sp i) := by
    rw [signedPerm_apply, revExtend_row, signedMap, lastSign]
    by_cases hi : i = Fin.last m
    · subst i
      simp only [decide_true, ite_true, Equiv.Perm.one_apply]
      change (mid m).rev = Equiv.swap (mid m) (mid' m) (mid m)
      rw [rev_mid, Equiv.swap_apply_left]
    · have h₁ : row .sp i ≠ mid m := by
        intro he
        have hval := congrArg Fin.val he
        exact hi (Fin.ext hval)
      have h₂ : row .sp i ≠ mid' m := by
        intro he
        have hval := congrArg Fin.val he
        exact i.isLt.ne hval
      simp [hi, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  ext x : 1
  rcases coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h₁, h₂⟩
  · exact h i
  · rw [signedPerm_rev, swap_rev, h]
  · exact (sp_not_middle x h₁ h₂).elim

theorem outerReflection_eq_reflection (m : ℕ) : outerReflection m = reflection m true ℂ := by
  rw [outerReflection, signedPerm_lastSign]
  rfl

theorem evenReflect_eq_epsilonTwist (m : ℕ) :
    evenReflect m = (epsilonTwist m true ℂ).toMonoidHom := by
  ext x : 1
  apply Subtype.ext
  rw [coe_evenReflect, outerReflection_eq_reflection]
  rfl

theorem IsEvenParameter.epsilonTwist {m : ℕ} (hR : EvenReflectionStatement m)
    {σ : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {ψ : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m σ ψ) :
    IsEvenParameter m (σ.comap (ClassicalForm.epsilonTwist m true ℂ).toMonoidHom
      (continuous_epsilonTwist _ _ _)) (reflectParameter m ψ) := by
  have he (f g : evenSO m true ℂ →* evenSO m true ℂ) (e : f = g)
      (hf : Continuous f) (hg : Continuous g) : pullback σ f hf = σ.comap g hg := by
    subst g
    rfl
  rw [← he _ _ (evenReflect_eq_epsilonTwist m) (continuous_evenReflect m)
    (continuous_epsilonTwist m true ℂ)]
  exact h.reflect hR

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

/-- Reflection of the residual parameter in the labelled dual Levi. -/
def reflectLeviParameter (φ : ComplexWeil →* EvenDualLevi c) : ComplexWeil →* EvenDualLevi c :=
  ((MonoidHom.fst _ _).comp φ).prod (reflectParameter (m - c.last) ((MonoidHom.snd _ _).comp φ))

theorem reflectLeviParameter_block (φ : ComplexWeil →* EvenDualLevi c) (z : ComplexWeil)
    (k : c.widen.ends) : (reflectLeviParameter c φ z).1 k = (φ z).1 k := rfl

theorem reflectLeviParameter_residual (φ : ComplexWeil →* EvenDualLevi c) (z : ComplexWeil) :
    (reflectLeviParameter c φ z).2 = evenReflect (m - c.last) (φ z).2 := rfl

theorem reflectLeviParameter_ambient (φ : ComplexWeil →* EvenDualLevi c) :
    (widenedEvenLeviEmbedding c).comp (reflectLeviParameter c φ) =
      reflectParameter m ((widenedEvenLeviEmbedding c).comp φ) := by
  ext z : 1
  apply Subtype.ext
  rw [MonoidHom.comp_apply, coe_widenedEvenLeviEmbedding, reflectLeviParameter_residual,
    coe_evenReflect, reflectParameter, MonoidHom.comp_apply, coe_evenReflect,
    MonoidHom.comp_apply, coe_widenedEvenLeviEmbedding, outerReflection_eq_reflection,
    outerReflection_eq_reflection, reflection_conj_leviHom]
  rfl

theorem conjugateIn_reflectLeviParameter (φ : ComplexWeil →* EvenDualLevi c) :
    ConjugateIn (evenO m true ℂ) ((widenedEvenLeviEmbedding c).comp φ)
      ((widenedEvenLeviEmbedding c).comp (reflectLeviParameter c φ)) := by
  rw [reflectLeviParameter_ambient]
  exact conjugateIn_reflectParameter m _

set_option quotPrecheck false in
local notation "P₀" => (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _)
  (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair
set_option quotPrecheck false in
local notation "L₀" => (evenRealized m true ℂ (isPositive_ofStar_complexMatrix _)).fullLevi P₀
  (even_stable_parabolic c true (isPositive_ofStar_complexMatrix _))
set_option quotPrecheck false in
local notation "C₀" => (evenRealized m true ℂ (isPositive_ofStar_complexMatrix _)).leviCharts P₀
  (even_stable_parabolic c true (isPositive_ofStar_complexMatrix _))
set_option quotPrecheck false in
local notation "e₀" =>
  evenLeviEquiv c true (isPositive_ofStar_complexMatrix _) (fun h => absurd h (by decide))
set_option quotPrecheck false in
local notation "β₀" => (epsilonTwist (m - c.last) true ℂ).toMonoidHom

/-- Transport of a parameter along the outer action on Hilbert block models. -/
theorem IsEvenLeviParameter.reflect_of_model (hGL : TemperedGLParameterStatement.{w})
    (hR : EvenReflectionStatement (m - c.last))
    {π π' : HilbertRepresentation.{0, w} (P₀).leviSubgroup}
    {φ : ComplexWeil →* EvenDualLevi c} (h : IsEvenLeviParameter c π φ)
    (hu : π'.IsUnitary) (hi : π'.IsIrreducible)
    [MeasurableSpace (specialComplexLevi m c).zeroGroup]
    [BorelSpace (specialComplexLevi m c).zeroGroup]
    (μ : Measure (specialComplexLevi m c).zeroGroup) [μ.IsHaarMeasure]
    (ht : IsTempered (specialComplexLevi m c) π' μ)
    (hmodel : ∀ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ))
      (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) true ℂ)),
      IsHilbertBlockModel _ _ e₀ π τ σ →
        IsHilbertBlockModel _ _ e₀ π' τ (σ.comap β₀ (continuous_epsilonTwist _ _ _))) :
    IsEvenLeviParameter c π' (reflectLeviParameter c φ) := by
  obtain ⟨τ, σ, χ, ψ, hB, hτ, _, hψ, rfl⟩ := h
  have hB' := hmodel τ σ hB
  have hσ' := (specialComplex_blocks_of_isTempered c hGL hu hi hB' μ ht).2
  exact ⟨τ, _, χ, _, hB', hτ, hσ', hψ.epsilonTwist hR, rfl⟩

set_option maxHeartbeats 800000 in
/-- Component descent with a single labelled parameter and its residual reflection.
For irreducible restriction both parameters occur on the restriction itself.
For reducible restriction they occur on the two exchanged constituents. -/
theorem fullComplex_parameter_cases (hGL : TemperedGLParameterStatement.{w})
    (hT : EvenTemperedPresentationStatement.{w} (m - c.last))
    (hR : EvenReflectionStatement (m - c.last))
    (π : HilbertRepresentation.{0, w} L₀) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialComplexLevi m c).zeroGroup]
    [BorelSpace (specialComplexLevi m c).zeroGroup]
    [MeasurableSpace L₀] [BorelSpace L₀]
    (μ : Measure (specialComplexLevi m c).zeroGroup) [μ.IsHaarMeasure]
    (hπ : (C₀).Tempered π (specialComplexLevi m c) μ
      ((IsometryModel.full (evenModel m true ℂ
        (isPositive_ofStar_complexMatrix _))).maximalCompact.subgroupOf L₀)) :
    (((C₀).onSubgroup π).IsIrreducible ∧
      ∃ φ, IsEvenLeviParameter c ((C₀).onSubgroup π) φ ∧
        IsEvenLeviParameter c ((C₀).onSubgroup π) (reflectLeviParameter c φ)) ∨
    ∃ (V : Submodule ℂ π.Space) (hV : (C₀).Constituent π V) (hW : (C₀).Constituent π Vᗮ),
      V.map (π.action (C₀).ε).toLinearMap = Vᗮ ∧ Vᗮ.map (π.action (C₀).ε).toLinearMap = V ∧
      ∃ φ, IsEvenLeviParameter c ((C₀).part π hV) φ ∧
        IsEvenLeviParameter c ((C₀).part π hW) (reflectLeviParameter c φ) := by
  have hc := levi_tempered_cases (evenRealized m true ℂ (isPositive_ofStar_complexMatrix _)) P₀
      (even_stable_parabolic c true (isPositive_ofStar_complexMatrix _)) π hπ hπi
  rcases hc with
    ⟨hirr, ht⟩ | ⟨V, hV, hW, h₁, h₂, iV, tV, iW, tW⟩
  · have hu : ((C₀).onSubgroup π).IsUnitary := fun g => hπ.1 _
    have hex := exists_isEvenLeviParameter c hGL hT ((C₀).onSubgroup π) hu hirr μ ht
    obtain ⟨φ, hφ⟩ := hex
    have h := hφ.1
    refine Or.inl ⟨hirr, φ, h, h.reflect_of_model c hGL hR (π' := (C₀).onSubgroup π) hu hirr μ ht ?_⟩
    exact fun τ σ hB => onSubgroup_outer (fun h => absurd h (by decide)) hπ.1 hB
  · have huV := (C₀).part_unitary π hπ.1 hV
    have huW := (C₀).part_unitary π hπ.1 hW
    have hex := exists_isEvenLeviParameter c hGL hT ((C₀).part π hV) huV iV μ tV
    obtain ⟨φ, hφ⟩ := hex
    have h := hφ.1
    refine Or.inr ⟨V, hV, hW, h₁, h₂, φ, h,
      h.reflect_of_model c hGL hR (π' := (C₀).part π hW) huW iW μ tW ?_⟩
    exact fun τ σ hB => part_outer (fun h => absurd h (by decide)) hπ.1 hV hW h₁ hB

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
