import Langlands.BaseChange.CuspidalPseudoCoefficientExistenceStatement
import Langlands.BaseChange.DeterminantSliceEllipticNonvanishingReduction
import Langlands.BaseChange.DeterminantSlicePseudoCoefficientReduction
import Langlands.BaseChange.InducedTwistedCharacterSpan
import Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted
import Langlands.BaseChange.PseudoCoefficientExistenceReduction
import Langlands.BaseChange.SquareIntegrableNotInduced
import Langlands.BaseChange.TwistedPseudoCoefficientSpectrumSplitting
import Langlands.BaseChange.TwistedProperInducedPseudoCoefficient

/-!
# Elliptic pseudo-coefficients for the discrete series of `GL_n(F)`: a reduction

For a nonarchimedean local field `F` of characteristic zero, the module proves that
`CuspidalPseudoCoefficientExistenceStatement` follows from four statements, all used at
`E = F`, `σ = 1`, `l = 1` where they concern a cyclic extension:

* `TwistedTracePaleyWienerStatement`, which together with
  `twistedPseudoCoefficientSpectrumSplitting` gives a functional `Φ` on distributions taking
  the value `1` at the character of `π`, vanishing at the other irreducible tempered
  characters with central character `χ` and on the span of the properly induced characters,
  and a test function `f₀` representing `Φ` on the irreducible characters. Since every
  properly induced character, irreducible or not, lies in the span of irreducible characters
  (`dual_twistedDistribution_inducedSigma_eq_zero`), `f₀` kills all of them: clauses (a) and
  (b) (Kazhdan 1986, Theorem K; Henniart–Lemaire 2011, II.5.13).
* `ProperInducedVanishingOrbitalStatement`, which gives clause (c) (the descent argument of
  the proof of Henniart–Lemaire 2011, II.5.14, Proposition 2 (2), stated for arbitrary test
  functions).
* `DeterminantSliceEllipticOrbitalCharacterStatement` and
  `SquareIntegrableCharacterNearIdentityStatement`, which give clause (d) through
  `determinantSliceEllipticNonvanishing_reduction` (Henniart–Lemaire 2011, II.6.7), once `f₀`
  is replaced by its average over determinant slices (`exists_sliceNormalized_average`).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands
open TwistedLeviPaleyWiener

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-! ## `σ = 1` on Levi products and on parabolic inductions -/

section SigmaOne

variable {F : Type u} [Field F] {n : ℕ}

/-- The action of `σ = 1` on a Levi product is the identity. -/
theorem leviAut_one_apply (B : BlockShape n) (m : B.Levi F) :
    leviAut (1 : F ≃ₐ[F] F) B m = m :=
  funext fun i => entrywiseAut_one_apply (m i)

/-- The identity map, as an isomorphism of a representation `Ξ` of a Levi product onto its
conjugate by `σ = 1`. -/
def leviSigmaIntertwinerOne (B : BlockShape n) {X : Type uV} [AddCommGroup X] [Module ℂ X]
    (Ξ : Representation ℂ (B.Levi F) X) :
    Ξ.Equiv (Ξ.comp (leviAut (1 : F ≃ₐ[F] F) B).toMonoidHom) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ X) fun g => by
    ext v
    simp [leviAut_one_apply]

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- For `σ = 1` and the identity intertwiner of the inducing representation, the induced
σ-intertwiner of a parabolic induction is the identity. -/
theorem smoothInducedSigmaIntertwiner_one_toLinearMap (B : BlockShape n) {X : Type uV}
    [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X) :
    (TwistedPaleyWiener.inducedSigmaIntertwiner (1 : F ≃ₐ[F] F) B Ξ
      (leviSigmaIntertwinerOne B Ξ)).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval _ _ (TwistedPaleyWiener.inducedSigmaIntertwiner (1 : F ≃ₐ[F] F) B Ξ
      (leviSigmaIntertwinerOne B Ξ) f) x = Induction.eval _ _ f x
  rw [TwistedPaleyWiener.eval_inducedSigmaIntertwiner]
  have hx : (entrywiseAut (1 : F ≃ₐ[F] F) n).symm x = x := by
    apply (entrywiseAut (1 : F ≃ₐ[F] F) n).injective
    rw [MulEquiv.apply_symm_apply, entrywiseAut_one_apply]
  rw [hx]
  rfl

end SigmaOne

/-! ## Clauses (a) and (b) -/

/-- From the twisted trace Paley–Wiener theorem at `E = F`, `σ = 1`: every irreducible
square-integrable `π` of `GL_n(F)`, `0 < n`, with central character `χ` has a
pseudo-coefficient killing the characters of all admissible parabolic inductions from
irreducible admissible representations of proper standard Levi subgroups. -/
theorem exists_pseudoCoefficient_properInducedCharacter_eq_zero
    (hPW : TwistedTracePaleyWienerStatement.{u, u, uV})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) (hn : 0 < n) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n F) V)
      (hπ : IsAdmissible π), π.IsIrreducible → IsSquareIntegrable π →
      ∀ χ : Subgroup.center (GeneralLinear n F) →* ℂˣ, HasCentralCharacterRep π χ →
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
      ∃ f : SchwartzBruhat (GeneralLinear n F),
        IsPseudoCoefficient μ χ π hπ f ∧
        ∀ B : BlockShape n, 2 ≤ B.length →
          ∀ (X : Type uV) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X),
            IsAdmissible Ξ → Ξ.IsIrreducible →
            ∀ h : IsAdmissible
                (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))),
              Character.distribution μ
                (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))) h f =
                0 := by
  classical
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr hsq χ hχ μ _
  have hds := isSigmaDiscreteSeries_one_of_isSquareIntegrable squareIntegrableNotInduced hirr hsq
  by_cases hn1 : n ≤ 1
  · -- No proper standard Levi subgroup: only clause (a) is needed.
    obtain ⟨φ, hφ, -⟩ := twistedProperInducedPseudoCoefficientExistence_of_spectrumSplitting
      hPW twistedPseudoCoefficientSpectrumSplitting F F 1 1 isCyclicAlgebra_one n hn V π hπ hds
      χ hχ (sigmaIntertwinerOne n π) μ
    refine ⟨φ, isPseudoCoefficient_of_isTwistedPseudoCoefficient_of_eq_refl μ
      (entrywiseAut_one_eq_refl n) (sigmaIntertwinerOne_toLinearMap n π) hφ, ?_⟩
    intro B hB
    have := B.length_le
    omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Φ, hdom, hreg, h1, h0, hproper⟩ :=
    twistedProperInducedFunctionalExistence_of_spectrumSplitting
      twistedPseudoCoefficientSpectrumSplitting F F 1 1 n isCyclicAlgebra_one hn2 V π hπ hds χ hχ
      (sigmaIntertwinerOne n π) μ
  obtain ⟨φ, hφ⟩ := hPW F F 1 1 n isCyclicAlgebra_one μ Φ hdom hreg
  have hτ : IsTwistedPseudoCoefficient μ (entrywiseAut (1 : F ≃ₐ[F] F) n) χ π hπ
      (sigmaIntertwinerOne n π) φ := by
    refine ⟨hχ, (hφ V π hπ hds.2.1 _).trans h1, ?_⟩
    intro W' _ _ τ' hτ' hirr' htemp' hχ' hne A'
    exact (hφ W' τ' hτ' hirr' A').trans (h0 W' τ' hτ' hirr' htemp' hχ' hne A')
  refine ⟨φ, isPseudoCoefficient_of_isTwistedPseudoCoefficient_of_eq_refl μ
    (entrywiseAut_one_eq_refl n) (sigmaIntertwinerOne_toLinearMap n π) hτ, ?_⟩
  intro B hB X _ _ Ξ hΞ hiΞ h
  -- `Λ = Φ - (evaluation at φ)` kills the irreducible characters, hence the induced one.
  let Λ : Module.Dual ℂ (Distribution (GeneralLinear n F)) :=
    Φ - Module.Dual.eval ℂ (SchwartzBruhat (GeneralLinear n F)) φ
  have hΛ : ∀ d ∈ twistedSpectrum.{uV, u} μ (entrywiseAut (1 : F ≃ₐ[F] F) n), Λ d = 0 := by
    rintro d ⟨W, iAdd, iMod, ρ, hρ, A, hirrρ, rfl⟩
    change Φ _ - _ = 0
    rw [Module.Dual.eval_apply, ← hφ W ρ hρ hirrρ A, sub_self]
  let BΞ := leviSigmaIntertwinerOne B Ξ
  have hzero := dual_twistedDistribution_inducedSigma_eq_zero isCyclicAlgebra_one hn μ Λ hΛ B Ξ
    hΞ hiΞ BΞ h
  have hΦ := hproper _
    (twistedDistribution_mem_sigmaProperInducedSpan (1 : F ≃ₐ[F] F) μ B hB Ξ hΞ hiΞ BΞ h)
  change Φ _ - _ = 0 at hzero
  rw [hΦ, Module.Dual.eval_apply, zero_sub, neg_eq_zero,
    smoothInducedSigmaIntertwiner_one_toLinearMap B Ξ, ← Module.End.one_eq_id,
    twistedDistribution_one] at hzero
  exact hzero

/-! ## The reduction -/

/-- `CuspidalPseudoCoefficientExistenceStatement` follows from the twisted trace Paley–Wiener
theorem, the vanishing off the elliptic set of the orbital integrals of test functions killing
the properly induced characters (both at `E = F`), the simple local trace formula for
pseudo-coefficients normalized on determinant slices, and the constancy near `1` of the
characters of square-integrable representations, at the same universe parameters
(Kazhdan 1986, Theorem K; Henniart–Lemaire 2011, II.5.13, II.5.14 and II.6.7). -/
def CuspidalPseudoCoefficientExistenceReductionStatement : Prop :=
  TwistedTracePaleyWienerStatement.{u, u, uV} →
    ProperInducedVanishingOrbitalStatement.{u, u, uV} →
      DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV} →
        SquareIntegrableCharacterNearIdentityStatement.{u, uV} →
          CuspidalPseudoCoefficientExistenceStatement.{u, uV}

/-- Proof of `CuspidalPseudoCoefficientExistenceReductionStatement`. Take `f₀` with clauses
(a) and (b) from `exists_pseudoCoefficient_properInducedCharacter_eq_zero`, and replace it by
its slice-normalized average `f` (`exists_sliceNormalized_average`), which keeps (a) and (b).
Clause (c) is `ProperInducedVanishingOrbitalStatement` at `σ = 1`, in the untwisted form
`orbitalIntegralsVanishOffElliptic_of_properInducedVanishing`, whose hypothesis on the
irreducible inductions is a special case of (b) for `f`. Clause (d) is
`determinantSliceEllipticNonvanishing_reduction`. -/
theorem cuspidalPseudoCoefficientExistenceReduction :
    CuspidalPseudoCoefficientExistenceReductionStatement.{u, uV} := by
  intro hPW hgeom hK hC F _ _ _ _ _ n hn
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  intro V _ _ π hπ hirr hsq χ hχ μ _
  obtain ⟨f₀, ha₀, hb₀⟩ :=
    exists_pseudoCoefficient_properInducedCharacter_eq_zero hPW F (r + 1) hn V π hπ hirr hsq χ hχ μ
  -- an open subgroup fixing a nonzero vector, under which `f₀` is left invariant
  have : Nontrivial V := by
    let := hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (r + 1) F)) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨Kv, hKv⟩ := hπ.1 v
  obtain ⟨K, hKle, -, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance _ {f₀} Kv
  have hKinv : ∀ k ∈ K, ∀ x, f₀ (k * x) = f₀ x := fun k hk x =>
    (hKf f₀ (Finset.mem_singleton_self _)).1 ⟨k, hk⟩ x
  have hχK : ∀ z : Subgroup.center (GeneralLinear (r + 1) F), (z : GeneralLinear (r + 1) F) ∈ K →
      χ z = 1 := by
    intro z hz
    have h1 : π z v = v := hKv ⟨(z : GeneralLinear (r + 1) F), hKle hz⟩
    rw [hχ z v] at h1
    have h2 : ((χ z : ℂ) - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    have h3 : (χ z : ℂ) - 1 = 0 := (smul_eq_zero.mp h2).resolve_right hv
    exact Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h3)
  -- the slice-normalized average
  obtain ⟨f, hnorm, hT1, hT2⟩ := exists_sliceNormalized_average hn χ f₀ K hKinv hχK
  have ha : IsPseudoCoefficient μ χ π hπ f := by
    refine ⟨ha₀.1, ?_, fun V' _ _ π' hπ' hi ht hc hne => ?_⟩
    · rw [hT1 _ (fun z h => distribution_leftTranslate_of_smul μ π hπ z (χ z) (hχ z) h)]
      exact ha₀.2.1
    · rw [hT1 _ (fun z h => distribution_leftTranslate_of_smul μ π' hπ' z (χ z) (hc z) h)]
      exact ha₀.2.2 V' π' hπ' hi ht hc hne
  have hb : ∀ B : BlockShape (r + 1), 2 ≤ B.length →
      ∀ (X : Type uV) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X),
        IsAdmissible Ξ → Ξ.IsIrreducible →
        ∀ h : IsAdmissible
            (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))),
          Character.distribution μ
            (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))) h f = 0 := by
    intro B hB X _ _ Ξ hΞ hiΞ h
    apply hT2
    intro z j
    obtain ⟨c, hc⟩ := exists_smul_smoothInduced_center B Ξ hΞ hiΞ z
    rw [distribution_leftTranslate_of_smul μ _ h _ c hc, sliceCut,
      distribution_smoothInduced_degreeWeight_eq_zero μ B Ξ hΞ hiΞ h f₀
        (fun Ξ' a b h' => hb₀ B hB X Ξ' a b h') (sliceWeight (r + 1) j), mul_zero]
  -- (c): orbital integrals vanish off the elliptic set
  have hc : OrbitalIntegralsVanishOffElliptic μ ⇑f :=
    orbitalIntegralsVanishOffElliptic_of_properInducedVanishing hgeom F (r + 1) hn μ f
      fun B hB X _ _ Ξ hΞ hiΞ _ h => hb B hB X Ξ hΞ hiΞ h
  exact ⟨f, ha, hb, hc,
    determinantSliceEllipticNonvanishing_reduction hK hC F (r + 1) hn V π hπ hirr hsq χ hχ μ f
      ha hb hnorm⟩

end Langlands.BaseChange
