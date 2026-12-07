import Langlands.BaseChange.CentralCharacterOrbitalDensity
import Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement
import Langlands.BaseChange.EllipticPseudoCoefficientOrbitalStatement
import Langlands.Representation.Character.WeightedTest

/-!
# Elliptic orbital integrals of all pseudo-coefficients from those of one

Two pseudo-coefficients of an irreducible square-integrable representation `π` of `GL_n(F)`
with central character `χ` have the same `χ`-weighted central averages of orbital integrals at
every regular semisimple element (`centralAverage_orbitalIntegral_eq_of_isPseudoCoefficient`).
Hence `EllipticPseudoCoefficientOrbitalStatement` follows from
`EllipticOrbitalPseudoCoefficientExistenceStatement`
(`ellipticPseudoCoefficientOrbital_of_existence`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The central character of an irreducible square-integrable representation of `GL_n(F)` is
unitary and has open kernel. -/
theorem isOpen_ker_and_norm_eq_one_of_isSquareIntegrable {V : Type uV} [AddCommGroup V]
    [Module ℂ V] {π : Representation ℂ (GeneralLinear n F) V} (hirr : π.IsIrreducible)
    (hsq : IsSquareIntegrable π) {χ : Subgroup.center (GeneralLinear n F) →* ℂˣ}
    (hχ : HasCentralCharacterRep π χ) :
    IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear n F))) ∧ ∀ z, ‖(χ z : ℂ)‖ = 1 := by
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  obtain ⟨μQ, hμQ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨-, c, -⟩ := hsq μQ
  have : Nontrivial V := by
    have : IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule π).mp hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hc : c.character = χ := by
    ext z
    have h := (c.acts z v).symm.trans (hχ z v)
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right hv)
  rw [← hc]
  exact ⟨c.isOpen_ker, c.norm_eq_one⟩

/-- **Two pseudo-coefficients have the same central averages of orbital integrals**
(Henniart–Lemaire 2011, II.5.14, Corollaire 1, for `σ = 1`). Let `π` be an irreducible
admissible square-integrable representation of `GL_n(F)`, `0 < n`, `F` of characteristic zero,
with central character `χ`, and let `f₁`, `f₂` be pseudo-coefficients of `π` relative to a Haar
measure `μ`. Then for every Haar measure `μZ` on the centre, every regular semisimple `γ`,
every right Haar measure `μγ` on the centralizer of `γ` and every compatible quotient measure
`νγ`, the `χ`-weighted central averages `∫_Z χ(z) O_γ(fᵢ(z ·)) dμZ(z)` agree. -/
theorem centralAverage_orbitalIntegral_eq_of_isPseudoCoefficient [CharZero F] (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : IsAdmissible π) (hirr : π.IsIrreducible) (hsq : IsSquareIntegrable π)
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (f₁ f₂ : SchwartzBruhat (GeneralLinear n F))
    (hf₁ : IsPseudoCoefficient μ χ π hπ f₁) (hf₂ : IsPseudoCoefficient μ χ π hπ f₂)
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    (γ : GeneralLinear n F) (hγ : IsRegularSemisimple γ)
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μγ νγ) :
    ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => f₁ (z.val * x)) ∂μZ =
      ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => f₂ (z.val * x)) ∂μZ := by
  obtain ⟨hχ, h₁1, h₁0⟩ := hf₁
  obtain ⟨-, h₂1, h₂0⟩ := hf₂
  obtain ⟨hχo, hχ1⟩ := isOpen_ker_and_norm_eq_one_of_isSquareIntegrable hirr hsq hχ
  refine centralAverage_orbitalIntegral_eq_of_temperedTraces.{u, uV} hn μ χ hχo hχ1 f₁ f₂ ?_
    μZ γ hγ μγ νγ hν
  intro W _ _ π' hπ' hirr' htemp' hχ'
  by_cases he : Nonempty (π'.Equiv π)
  · obtain ⟨e⟩ := he
    rw [Character.distribution_eq_of_equiv μ hπ' hπ e, h₁1, h₂1]
  · have he' : IsEmpty (π'.Equiv π) := not_nonempty_iff.mp he
    rw [h₁0 W π' hπ' hirr' htemp' hχ' he', h₂0 W π' hπ' hirr' htemp' hχ' he']

end

/-- **Reduction to one pseudo-coefficient.** `EllipticOrbitalPseudoCoefficientExistenceStatement`
implies `EllipticPseudoCoefficientOrbitalStatement`: every pseudo-coefficient `f` has the same
`χ`-weighted central averages of orbital integrals as the pseudo-coefficient supplied by the
existence statement. The hypothesis `OrbitalIntegralsVanishOffElliptic μ ⇑f` of the target is
not used. -/
theorem ellipticPseudoCoefficientOrbital_of_existence
    (h : EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV}) :
    EllipticPseudoCoefficientOrbitalStatement.{u, uV} := by
  intro F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr hsq χ hχ μ _ f hf _ μZ _ γ hγ μγ _ _ νγ hν θ hθ
  obtain ⟨f₀, hf₀, hid⟩ := h F n hn V π hπ hirr hsq χ hχ μ
  obtain ⟨c, hc, hceq⟩ := hid μZ γ hγ μγ νγ hν θ hθ
  refine ⟨c, hc, ?_⟩
  rw [centralAverage_orbitalIntegral_eq_of_isPseudoCoefficient hn π hπ hirr hsq χ μ f f₀ hf hf₀
    μZ γ hγ.isRegularSemisimple μγ νγ hν]
  exact hceq

end Langlands.BaseChange
