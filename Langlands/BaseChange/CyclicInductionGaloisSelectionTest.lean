import Langlands.BaseChange.CyclicInductionGaloisCompatibilityElliptic
import Langlands.BaseChange.CyclicInductionRegularDensity
import Langlands.BaseChange.OrdinaryOrbitalRegularNeighborhood
import Langlands.BaseChange.TraceVanishingOfOrbitalIntegrals
import Langlands.JacquetLanglands.LocalFieldNormChange
import Langlands.Representation.Character.TransportProof
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Unitary.Restriction
import Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationReduction

/-!
# Galois averaging of a discrete-series selection test

In the globalization of Henniart–Herb, §8.3–8.7, the distinguished test singles out a local
discrete series. For a test on the determinant-unit slice, the sum of its Galois translates
can select a conjugate of the same discrete series. The trace on the original series remains
nonzero, and the sum has nonzero orbital integrals on an open set of elliptic elements that
are regular under restriction of scalars.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Langlands.QuotientIntegration
open Langlands.TraceFormula
open scoped BigOperators

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV uW

section Selector

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {r : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- `π` is equivalent to a unitary unramified determinant twist of `τ`. -/
def IsUnitaryUnramifiedDeterminantTwist
    (π : Representation ℂ (GeneralLinear (r + 1) E) W)
    (τ : Representation ℂ (GeneralLinear (r + 1) E) V) : Prop :=
  ∃ η : Eˣ →* ℂˣ,
    (∀ t, Plancherel.fieldNormUnits E t = 1 → η t = 1) ∧ (∀ t, ‖(η t : ℂ)‖ = 1) ∧
      Nonempty ((twist (η.comp GeneralLinear.determinant) τ).Equiv π)

variable [T2Space (GeneralLinear (r + 1) E)] [LocallyCompactSpace (GeneralLinear (r + 1) E)]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) E)]
  [MeasurableSpace (GeneralLinear (r + 1) E)] [BorelSpace (GeneralLinear (r + 1) E)]

/-- Among generic unitarizable representations, a nonzero trace on `φ` selects a
unitary unramified determinant twist of `τ`. -/
def SelectsUnitaryUnramifiedTwists
    (τ : Representation ℂ (GeneralLinear (r + 1) E) V)
    (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (r + 1) E)) : Prop :=
  ∀ (X : Type uW) [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ (GeneralLinear (r + 1) E) X) (hπ : IsAdmissible π),
    IsUnitarizable π → (∃ ψ : UnitaryAdditiveCharacter E, Whittaker.IsGeneric ψ r π) →
    Character.distribution μ π hπ φ ≠ 0 → IsUnitaryUnramifiedDeterminantTwist π τ

private theorem distribution_eq_of_unitaryUnramifiedDeterminantTwist
    {τ : Representation ℂ (GeneralLinear (r + 1) E) V}
    {π : Representation ℂ (GeneralLinear (r + 1) E) W}
    (hτ : IsAdmissible τ) (hπ : IsAdmissible π) (htwist : IsUnitaryUnramifiedDeterminantTwist π τ)
    (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (r + 1) E))
    (hsupp : ∀ g, φ g ≠ 0 → determinantNorm E (r + 1) g = 1) :
    Character.distribution μ π hπ φ = Character.distribution μ τ hτ φ := by
  obtain ⟨η, hη, _, ⟨e⟩⟩ := htwist
  let χ := η.comp (GeneralLinear.determinant (n := r + 1))
  have hχ : IsOpen (χ.ker : Set (GeneralLinear (r + 1) E)) :=
    Subgroup.isOpen_mono (fun g hg => hη (GeneralLinear.determinant g) hg)
      (isOpen_determinantNorm_ker E (r + 1))
  have hloc := ParabolicConstantTerm.isLocallyConstant_of_isOpen_ker χ hχ
  have he := (isAdmissible_iff_of_equiv e).2 hπ
  have hw : Character.weightedTest χ hloc φ = φ := by
    ext g
    by_cases hg : φ g = 0
    · simp [hg]
    · have hχg : χ g = 1 := hη (GeneralLinear.determinant g) (hsupp g hg)
      simp [hχg]
  rw [← Character.distribution_eq_of_equiv μ he hπ e,
    Character.distribution_twist_weightedTest μ τ hτ χ hloc he, hw]

end Selector

section Galois

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
  {r : ℕ}

private theorem generic_comp_entrywiseAut
    {X : Type uW} [AddCommGroup X] [Module ℂ X]
    (π : Representation ℂ (GeneralLinear (r + 1) E) X)
    (hgen : ∃ ψ : UnitaryAdditiveCharacter E, Whittaker.IsGeneric ψ r π) (s : E ≃ₐ[F] E) :
    ∃ ψ : UnitaryAdditiveCharacter E,
      Whittaker.IsGeneric ψ r (π.comp (TwistedVanDijk.entrywiseContinuousAut s (r + 1)).symm.toMonoidHom) := by
  obtain ⟨ψ, hψ⟩ := hgen
  exact ⟨_, isGeneric_of_ringEquiv s.symm.toRingEquiv (continuous_algEquiv s.symm)
    (continuous_algEquiv s) π _ (fun _ => rfl) ψ hψ⟩

variable [T2Space (GeneralLinear (r + 1) E)] [LocallyCompactSpace (GeneralLinear (r + 1) E)]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) E)]
  [MeasurableSpace (GeneralLinear (r + 1) E)] [BorelSpace (GeneralLinear (r + 1) E)]

private theorem distribution_pullback_entrywiseAut
    {X : Type uW} [AddCommGroup X] [Module ℂ X]
    (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
    (π : Representation ℂ (GeneralLinear (r + 1) E) X) (hπ : IsAdmissible π)
    (s : E ≃ₐ[F] E) (φ : SchwartzBruhat (GeneralLinear (r + 1) E)) :
    let a := TwistedVanDijk.entrywiseContinuousAut s (r + 1)
    ∀ hπ' : IsAdmissible (π.comp a.symm.toMonoidHom),
      Character.distribution μ π hπ (Hecke.TestFunction.pullback a.toHomeomorph φ) =
        Character.distribution μ (π.comp a.symm.toMonoidHom) hπ' φ := by
  dsimp only
  intro hπ'
  let a := TwistedVanDijk.entrywiseContinuousAut s (r + 1)
  have ha : MeasurePreserving a μ μ :=
    ⟨a.continuous.measurable, TwistedVanDijk.map_entrywiseAut_eq s μ⟩
  have ha' : MeasurePreserving a.symm μ μ :=
    ha.symm a.toHomeomorph.toMeasurableEquiv
  exact (Character.distribution_comp_automorphism μ π a.symm ha' hπ hπ' φ).symm

end Galois

/-- Summing the Galois translates of a selector on `|det| = 1` gives an invariant test
which selects unramified unitary twists up to Galois conjugacy and has nonzero trace
on the reference representation. Its
orbital integrals vanish off the elliptic set, satisfy the transfer condition and are
nonzero on a nonempty open set of elliptic points regular under restriction of scalars. -/
def CyclicInductionGaloisSelectionTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (d r : ℕ), IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
    haveI := LocalFieldTopology.generalLinear_t2Space E (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
    letI : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
    haveI : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) V) (hτ : IsAdmissible τ),
      IsUnitarizable τ → (∃ ψ : UnitaryAdditiveCharacter E, Whittaker.IsGeneric ψ r τ) →
    ∀ φ : SchwartzBruhat (GeneralLinear (r + 1) E),
      (∀ g, φ g ≠ 0 → determinantNorm E (r + 1) g = 1) →
      OrbitalIntegralsVanishOffElliptic μ ⇑φ → Character.distribution μ τ hτ φ ≠ 0 →
      SelectsUnitaryUnramifiedTwists.{v, uV, uV} τ μ φ →
      SelectsUnitaryUnramifiedTwists.{v, uV, uW} τ μ φ →
      ∃ Φ : SchwartzBruhat (GeneralLinear (r + 1) E),
        (∀ (s : E ≃ₐ[F] E) g, Φ (entrywiseAut s (r + 1) g) = Φ g) ∧
        (∀ g, Φ g ≠ 0 → determinantNorm E (r + 1) g = 1) ∧
        OrbitalIntegralsVanishOffElliptic μ ⇑Φ ∧
        IsKappaTransferCompatible b κ σ e₀ μ ⇑Φ ∧ Character.distribution μ τ hτ Φ ≠ 0 ∧
        (∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
          (π : Representation ℂ (GeneralLinear (r + 1) E) W) (hπ : IsAdmissible π),
          IsUnitarizable π → (∃ ψ : UnitaryAdditiveCharacter E, Whittaker.IsGeneric ψ r π) →
          Character.distribution μ π hπ Φ ≠ 0 →
          ∃ s : E ≃ₐ[F] E, IsUnitaryUnramifiedDeterminantTwist
            (π.comp (TwistedVanDijk.entrywiseContinuousAut s (r + 1)).symm.toMonoidHom) τ) ∧
        ∃ U : Set (GeneralLinear (r + 1) E), IsOpen U ∧ U.Nonempty ∧
          ∀ γ ∈ U, IsRegularElliptic γ ∧ IsRegularSemisimple (restrictionEmbedding b (r + 1) γ) ∧
            ∀ (μ' : Measure (GeneralLinear (r + 1) E)) [μ'.IsHaarMeasure]
              (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
              (νγ : Measure (LeftQuotient (glCentralizer γ))),
              IsCompatible (glCentralizer γ) μ' μγ νγ → orbitalIntegral γ νγ ⇑Φ ≠ 0

set_option maxHeartbeats 800000 in
/-- Transport the traces and orbital integrals of the summands. Every nonzero summand in the
reference trace equals the trace of the original selector, including the identity summand. -/
theorem cyclicInductionGaloisSelectionTest :
    CyclicInductionGaloisSelectionTestStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ d r hσ κ hκ b e₀ he₀ hfix
  let := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  let : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
  let : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  let : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  intro μ _ V _ _ τ hτ hτunit hτgen φ hsupp hell hτne hselτ hsel
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let a := fun s : E ≃ₐ[F] E => TwistedVanDijk.entrywiseContinuousAut s (r + 1)
  let f := fun s => Hecke.TestFunction.pullback (a s).toHomeomorph φ
  let Φ : SchwartzBruhat (GeneralLinear (r + 1) E) := ∑ s, f s
  have hΦ (g : GeneralLinear (r + 1) E) : Φ g = ∑ s : E ≃ₐ[F] E, φ (entrywiseAut s (r + 1) g) := by
    simp only [Φ, Submodule.coe_sum, Finset.sum_apply]
    rfl
  have hΦinv (s : E ≃ₐ[F] E) (g : GeneralLinear (r + 1) E) :
      Φ (entrywiseAut s (r + 1) g) = Φ g := by
    rw [hΦ, hΦ]
    simp only [← entrywiseAut_mul_apply]
    exact Equiv.sum_comp (Equiv.mulRight s) (fun t => φ (entrywiseAut t (r + 1) g))
  have hΦell : OrbitalIntegralsVanishOffElliptic μ ⇑Φ := by
    intro γ hreg hnonell μγ _ _ νγ hc
    have hsum : twistedOrbitFunction (MonoidHom.id _) γ ⇑Φ =
        fun q => ∑ s, twistedOrbitFunction (MonoidHom.id _) γ ⇑(f s) q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => exact hΦ (x⁻¹ * γ * x)
    change (∫ q, twistedOrbitFunction (MonoidHom.id _) γ ⇑Φ q ∂νγ) = 0
    rw [hsum, integral_finsetSum _ fun s _ =>
      (ordinaryOrbitalRegularNeighborhood E (r + 1) (f s) γ hreg μ μγ νγ hc).1]
    apply Finset.sum_eq_zero
    intro s _
    have hreg' : IsRegularSemisimple (a s γ) := by
      change (entrywiseAut s (r + 1) γ : Matrix (Fin (r + 1)) (Fin (r + 1)) E).charpoly.Separable
      rw [charpoly_entrywiseAut]
      exact hreg.map
    have hnonell' : ¬ IsRegularElliptic (a s γ) :=
      fun h => hnonell ⟨hreg, (irreducible_charpoly_entrywiseAut_iff s γ).1 h.2⟩
    let μs := μγ.map (glCentralizerMap (a s) γ)
    let νs := νγ.map (glOrbitQuotientMap (a s) γ)
    have : μs.IsHaarMeasure := (glCentralizerMap (a s) γ).isHaarMeasure_map μγ
    have : μs.IsMulRightInvariant := isMulRightInvariant_map_glCentralizerMap (a s) γ μγ
    have hcs := isCompatible_glCentralizerMap (a s) γ μ
      (TwistedVanDijk.map_entrywiseAut_eq s μ) μγ νγ hc
    change orbitalIntegral γ νγ (⇑φ ∘ a s) = 0
    rw [← orbitalIntegral_glOrbitQuotientMap]
    exact hell (a s γ) hreg' hnonell' μs νs hcs
  have hΦne : Character.distribution μ τ hτ Φ ≠ 0 := by
    let c := Character.distribution μ τ hτ φ
    let tr := fun s => Character.distribution μ τ hτ (f s)
    have htr (s : E ≃ₐ[F] E) (hs : tr s ≠ 0) : tr s = c := by
      let τs := τ.comp (a s).symm.toMonoidHom
      have hτs := isAdmissible_comp_continuousMulEquiv τ (a s).symm hτ
      have htransport : tr s = Character.distribution μ τs hτs φ :=
        distribution_pullback_entrywiseAut μ τ hτ s φ hτs
      have ht := hselτ V τs hτs (hτunit.comp (a s).symm.toMonoidHom)
        (generic_comp_entrywiseAut τ hτgen s) (htransport ▸ hs)
      exact htransport.trans
        (distribution_eq_of_unitaryUnramifiedDeterminantTwist hτ hτs ht μ φ hsupp)
    have htr₁ : tr 1 = c := by
      have h₁ : f 1 = φ := by
        ext g
        change φ (entrywiseAut (1 : E ≃ₐ[F] E) (r + 1) g) = φ g
        rw [entrywiseAut_one_apply]
      exact congrArg (Character.distribution μ τ hτ) h₁
    have hmem : (1 : E ≃ₐ[F] E) ∈ Finset.univ.filter (fun s => tr s ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, htr₁ ▸ hτne⟩
    change Character.distribution μ τ hτ (∑ s, f s) ≠ 0
    rw [map_sum]
    change (∑ s, tr s) ≠ 0
    have heq : ∑ s, tr s = ∑ s, if tr s ≠ 0 then c else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : tr s = 0
      · simp [hs]
      · simpa only [ite_eq_left hs] using htr s hs
    rw [heq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.2 ⟨1, hmem⟩).ne') hτne
  refine ⟨Φ, hΦinv, ?_, hΦell,
    isKappaTransferCompatible_of_entrywiseAut_of_vanishOffElliptic hσ (Nat.succ_pos r)
      κ hκ b he₀ hfix μ (hΦinv σ) hΦell, hΦne, ?_, ?_⟩
  · intro g hg
    rw [hΦ] at hg
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    exact (determinantNorm_generalLinearRingEquiv s.toRingEquiv
      (continuous_algEquiv s) (continuous_algEquiv s.symm) g).symm.trans
        (hsupp _ hs)
  · intro W _ _ π hπ hπunit hπgen hπne
    change Character.distribution μ π hπ (∑ s, f s) ≠ 0 at hπne
    rw [map_sum] at hπne
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hπne
    let πs := π.comp (a s).symm.toMonoidHom
    have hπs := isAdmissible_comp_continuousMulEquiv π (a s).symm hπ
    have htransport : Character.distribution μ π hπ (f s) =
        Character.distribution μ πs hπs φ :=
      distribution_pullback_entrywiseAut μ π hπ s φ hπs
    exact ⟨s, hsel W πs hπs (hπunit.comp (a s).symm.toMonoidHom)
      (generic_comp_entrywiseAut π hπgen s) (htransport ▸ hs)⟩
  · obtain ⟨γ, hreg, μγ, hμγ, hμγright, νγ, hc, hne⟩ :
        ∃ (γ : GeneralLinear (r + 1) E), IsRegularSemisimple γ ∧
          ∃ (μγ : Measure (glCentralizer γ)) (_ : μγ.IsHaarMeasure)
            (hμγright : μγ.IsMulRightInvariant) (νγ : Measure (LeftQuotient (glCentralizer γ))),
            letI := hμγright
            IsCompatible (glCentralizer γ) μ μγ νγ ∧ orbitalIntegral γ νγ ⇑Φ ≠ 0 := by
      by_contra h
      apply hΦne
      apply traceVanishingOfOrbitalIntegrals E (r + 1) μ V τ hτ
        (hτgen.elim fun _ hgen => hgen.1) Φ
      intro γ hreg μγ hμγ hμγright νγ hc
      by_contra hne
      exact h ⟨γ, hreg, μγ, hμγ, hμγright, νγ, hc, hne⟩
    let := hμγ
    let := hμγright
    have hγ : IsRegularElliptic γ := by
      by_contra h
      exact hne (hΦell γ hreg h μγ νγ hc)
    obtain ⟨U, hU, hγU, hwin⟩ :=
      (ordinaryOrbitalRegularNeighborhood E (r + 1) Φ γ hreg μ μγ νγ hc).2 hne
    obtain ⟨γ', hγ'U, hγ'ell, hγ'reg⟩ :=
      exists_mem_regularElliptic_restrictionRegular hσ b (Nat.succ_pos r) hγ (hU.mem_nhds hγU)
    refine ⟨U ∩ {g | IsRegularElliptic g ∧
      IsRegularSemisimple (restrictionEmbedding b (r + 1) g)},
      hU.inter (isOpen_regularElliptic_restrictionRegular b (r + 1)), ⟨γ', hγ'U, hγ'ell, hγ'reg⟩, ?_⟩
    intro g hg
    exact ⟨hg.2.1, hg.2.2, (hwin g hg.1).2⟩

end Langlands.BaseChange
