import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.CuspidalPseudoCoefficientExistenceReduction
import Langlands.BaseChange.TwistedPaleyWienerLeviReduction
import Langlands.BaseChange.TwistedLeviJacquetDescentProof
import Langlands.BaseChange.TwistedLeviDiscretePaleyWienerProof
import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted
import Langlands.BaseChange.DeterminantSlicePseudoCoefficientReduction
import Langlands.Representation.Character.WeightedTest

/-!
# Sums of discrete series characters on the regular elliptic set

Let `K` be a nonarchimedean local field of characteristic zero, `0 < n`, and `ρ i` (`i` in a
nonempty finite type) irreducible square-integrable representations of `GL_n(K)` on a common
space. Then the sum of their characters is nonzero on some test function supported in the
regular elliptic set (`exists_ellipticSupported_sum_distribution_ne_zero`), and on some test
function supported in any open set of regular semisimple elements that meets every
neighbourhood of every regular elliptic element
(`exists_supported_sum_distribution_ne_zero`).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands
open scoped BigOperators _root_.Topology

universe v uI uW

section

variable {K : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] {n : ℕ}
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

omit [CharZero K] in
/-- An irreducible square-integrable representation of `GL_n(K)` has a central character. -/
theorem exists_hasCentralCharacterRep_of_isSquareIntegrable
    {ρ : Representation ℂ (GeneralLinear n K) W} (hsq : IsSquareIntegrable ρ) :
    ∃ χ : Subgroup.center (GeneralLinear n K) →* ℂˣ, HasCentralCharacterRep ρ χ := by
  have := LocalFieldTopology.generalLinear_locallyCompactSpace K n
  let := centralQuotientMeasurableSpace K n
  have := centralQuotientBorelSpace K n
  obtain ⟨-, c, -⟩ := hsq (Measure.haarMeasure (Classical.arbitrary _))
  exact ⟨c.character, c.acts⟩

variable [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
  [T2Space (GeneralLinear n K)] [LocallyCompactSpace (GeneralLinear n K)]
  [TotallyDisconnectedSpace (GeneralLinear n K)]
variable {I : Type uI} [Fintype I]

/-- For a nonempty finite family of irreducible square-integrable representations `ρ i` of
`GL_n(K)`, the sum `∑ i, tr ρ i (f)` is nonzero for some test function `f` supported in the
regular elliptic set. This is a derived assertion, stated for its use in Henniart–Herb 1995,
§8.12 (printed p. 178), where the family consists of the Galois conjugates of one discrete
series representation; the source deduces it from the linear independence of characters on the
elliptic set.

Let `φ` be a pseudo-coefficient of `ρ i₀` whose character vanishes on all proper parabolic
inductions. Its left translates `φ_z` by central elements `z` have the same property, so their
orbital integrals vanish off the elliptic set (the orbital-support input; compare
Arthur–Clozel 1989, Chapter 1, Lemma 2.12 (ii), printed p. 19, on the twisted orbital integrals
of a pseudo-coefficient of one `σ`-discrete representation). If the sum vanished on all elliptically supported
test functions, elliptic trace determination would give `∑ i, ω_i(z) tr ρ i (φ) = 0` for all
`z`, with `ω_i` the central character of `ρ i`. By linear independence of characters, the sum of
`tr ρ i (φ)` over the `i` with `ω_i = ω_{i₀}` vanishes; but this sum is the number of `i` with
`ρ i ≅ ρ i₀`, which is positive. -/
theorem exists_ellipticSupported_sum_distribution_ne_zero (hn : 0 < n)
    (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
    (ρ : I → Representation ℂ (GeneralLinear n K) W) (hirr : ∀ i, (ρ i).IsIrreducible)
    (hsq : ∀ i, IsSquareIntegrable (ρ i)) (i₀ : I) :
    ∃ f : SchwartzBruhat (GeneralLinear n K), IsEllipticSupported (f : GeneralLinear n K → ℂ) ∧
      ∑ i, Character.distribution μ (ρ i) (hsq i).isAdmissible f ≠ 0 := by
  classical
  obtain ⟨hborel⟩ := ‹BorelSpace (GeneralLinear n K)›
  subst hborel
  let _ : MeasurableSpace (GeneralLinear n K) := borel _
  have _ : BorelSpace (GeneralLinear n K) := ⟨rfl⟩
  have hadm : ∀ i, IsAdmissible (ρ i) := fun i => (hsq i).isAdmissible
  by_contra hcon
  push Not at hcon
  -- elliptic determination of traces
  have hdet := ellipticTraceDetermination K n hn μ I (fun _ => W) ρ hadm hirr (fun _ => 1)
    (fun f hf => by simpa only [one_mul] using hcon f hf)
  choose χ hχ using fun i => exists_hasCentralCharacterRep_of_isSquareIntegrable (hsq i)
  -- a pseudo-coefficient of `ρ i₀` killing the proper parabolic inductions
  have hPW : TwistedTracePaleyWienerStatement.{v, v, uW} :=
    TwistedLeviPaleyWiener.twistedTracePaleyWiener_of_jacquetDescent_discrete
      TwistedLeviPaleyWiener.twistedLeviJacquetDescent
      TwistedLeviPaleyWiener.twistedLeviDiscretePaleyWiener
  obtain ⟨φ, hpc, hprop⟩ := exists_pseudoCoefficient_properInducedCharacter_eq_zero hPW K n hn
    W (ρ i₀) (hadm i₀) (hirr i₀) (hsq i₀) (χ i₀) (hχ i₀) μ
  let c : I → ℂ := fun i => Character.distribution μ (ρ i) (hadm i) φ
  -- central translates
  have htrans (z : Subgroup.center (GeneralLinear n K)) :
      ∑ i, ((χ i z : ℂˣ) : ℂ) * c i = 0 := by
    have hvan : OrbitalIntegralsVanishOffElliptic μ
        ⇑(Hecke.TestFunction.leftTranslate (z : GeneralLinear n K) φ) := by
      refine orbitalIntegralsVanishOffElliptic_of_properInducedVanishing
        properInducedVanishingOrbital K n hn μ _ ?_
      intro B hB X _ _ Ξ hΞ hiΞ _ h
      obtain ⟨a, ha⟩ := exists_smul_smoothInduced_center B Ξ hΞ hiΞ z
      rw [distribution_leftTranslate_of_smul μ _ h _ a ha, hprop B hB X Ξ hΞ hiΞ h, mul_zero]
    calc ∑ i, ((χ i z : ℂˣ) : ℂ) * c i
        = ∑ i, (fun _ => (1 : ℂ)) i * Character.distribution μ (ρ i) (hadm i)
            (Hecke.TestFunction.leftTranslate (z : GeneralLinear n K) φ) :=
          Finset.sum_congr rfl fun i _ => by
            rw [one_mul, distribution_leftTranslate_of_smul μ (ρ i) (hadm i) _ _ (hχ i z)]
      _ = 0 := hdet _ hvan
  -- linear independence of the central characters
  let Z := Subgroup.center (GeneralLinear n K)
  let ψ : I → (Z →* ℂ) := fun i => (Units.coeHom ℂ).comp (χ i)
  let S : Finset (Z →* ℂ) := Finset.univ.image ψ
  let g : (Z →* ℂ) → ℂ := fun ψ' => ∑ i ∈ Finset.univ.filter (fun i => ψ i = ψ'), c i
  have hfib : ∑ ψ' ∈ S, g ψ' • (ψ' : Z → ℂ) = 0 := by
    calc ∑ ψ' ∈ S, g ψ' • (ψ' : Z → ℂ)
        = ∑ ψ' ∈ S, ∑ i ∈ Finset.univ.filter (fun i => ψ i = ψ'), c i • (ψ i : Z → ℂ) := by
          refine Finset.sum_congr rfl fun ψ' _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.1 hi).2]
      _ = ∑ i, c i • (ψ i : Z → ℂ) :=
          Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem ψ (Finset.mem_univ i)) _
      _ = 0 := by
          funext z
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [← htrans z]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ψ, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply]
          ring
  have hg := linearIndependent_iff'.1 (linearIndependent_monoidHom Z ℂ) S g hfib (ψ i₀)
    (Finset.mem_image_of_mem ψ (Finset.mem_univ i₀))
  -- the coefficient of `ω_{i₀}` counts the `i` with `ρ i ≅ ρ i₀`
  have hval : ∀ i ∈ Finset.univ.filter (fun i => ψ i = ψ i₀),
      c i = if Nonempty ((ρ i).Equiv (ρ i₀)) then 1 else 0 := by
    intro i hi
    have hψ : ψ i = ψ i₀ := (Finset.mem_filter.1 hi).2
    have hcc : HasCentralCharacterRep (ρ i) (χ i₀) := by
      intro z v
      rw [hχ i z v]
      have hz := DFunLike.congr_fun hψ z
      simp only [ψ, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply] at hz
      rw [hz]
    split_ifs with he
    · obtain ⟨e⟩ := he
      change Character.distribution μ (ρ i) (hadm i) φ = 1
      rw [Character.distribution_eq_of_equiv μ (hadm i) (hadm i₀) e]
      exact hpc.2.1
    · exact hpc.2.2 W (ρ i) (hadm i) (hirr i) (isTemperedRep_of_isSquareIntegrable (hsq i)) hcc
        (not_nonempty_iff.1 he)
  have hcount : g (ψ i₀) = (((Finset.univ.filter (fun i => ψ i = ψ i₀)).filter
      (fun i => Nonempty ((ρ i).Equiv (ρ i₀)))).card : ℂ) := by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl hval
  have hmem : i₀ ∈ (Finset.univ.filter (fun i => ψ i = ψ i₀)).filter
      (fun i => Nonempty ((ρ i).Equiv (ρ i₀))) :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩,
      ⟨Representation.Equiv.refl _⟩⟩
  rw [hcount] at hg
  exact (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i₀, hmem⟩).ne') hg

/-- Henniart–Herb 1995, §8.12: for a nonempty finite family of irreducible square-integrable
representations `ρ i` of `GL_n(K)` and an open set `U` of regular semisimple elements that meets
every neighbourhood of every regular elliptic element, the sum `∑ i, tr ρ i (f)` is nonzero for
some test function `f` supported in `U`.

Otherwise the sum `Θ` of the character functions of the `ρ i` (Harish-Chandra's local
integrability theorem) vanishes on `U`, since it is locally constant at regular semisimple
elements. By local constancy and density it vanishes on the regular elliptic set, so the sum of
the characters vanishes on every test function supported in the regular elliptic set,
contradicting `exists_ellipticSupported_sum_distribution_ne_zero`. -/
theorem exists_supported_sum_distribution_ne_zero (hn : 0 < n)
    (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
    (ρ : I → Representation ℂ (GeneralLinear n K) W) (hirr : ∀ i, (ρ i).IsIrreducible)
    (hsq : ∀ i, IsSquareIntegrable (ρ i)) (i₀ : I) {U : Set (GeneralLinear n K)}
    (hUo : IsOpen U) (hUreg : ∀ g ∈ U, IsRegularSemisimple g)
    (hdense : ∀ g, IsRegularElliptic g → ∀ N ∈ 𝓝 g, ∃ h ∈ N, h ∈ U) :
    ∃ f : SchwartzBruhat (GeneralLinear n K), (∀ g, f g ≠ 0 → g ∈ U) ∧
      ∑ i, Character.distribution μ (ρ i) (hsq i).isAdmissible f ≠ 0 := by
  classical
  obtain ⟨f₁, hf₁ell, hf₁⟩ :=
    exists_ellipticSupported_sum_distribution_ne_zero hn μ ρ hirr hsq i₀
  obtain ⟨hborel⟩ := ‹BorelSpace (GeneralLinear n K)›
  subst hborel
  let _ : MeasurableSpace (GeneralLinear n K) := borel _
  have _ : BorelSpace (GeneralLinear n K) := ⟨rfl⟩
  have hadm : ∀ i, IsAdmissible (ρ i) := fun i => (hsq i).isAdmissible
  by_contra hcon
  push Not at hcon
  -- character functions
  choose Θ hΘ hΘloc using fun i => characterLocalIntegrability K n (ρ i) (hadm i) (hirr i)
  let Θs : GeneralLinear n K → ℂ := fun x => ∑ i, Θ i x
  have hint (φ : SchwartzBruhat (GeneralLinear n K)) (i : I) :
      Integrable (fun x => φ x * Θ i x) μ :=
    (hΘ i μ).1.integrable_smul_left_of_hasCompactSupport φ.locallyConstant.continuous
      φ.hasCompactSupport
  have hsum (φ : SchwartzBruhat (GeneralLinear n K)) :
      ∑ i, Character.distribution μ (ρ i) (hadm i) φ = ∫ x, φ x * Θs x ∂μ := by
    simp only [Θs, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hint φ i]
    exact Finset.sum_congr rfl fun i _ => (hΘ i μ).2 φ
  have hΘsloc (g : GeneralLinear n K) (hg : IsRegularSemisimple g) :
      ∀ᶠ x in 𝓝 g, Θs x = Θs g := by
    have h : ∀ᶠ x in 𝓝 g, ∀ i, Θ i x = Θ i g :=
      Filter.eventually_all.2 fun i => hΘloc i g hg
    filter_upwards [h] with x hx
    simp only [Θs, hx]
  have hU0 (g : GeneralLinear n K) (hg : g ∈ U) : Θs g = 0 :=
    eq_zero_of_forall_integral_mul_eq_zero μ (hΘsloc g (hUreg g hg)) hUo hg fun φ hφ => by
      rw [← hsum φ]
      exact hcon φ fun x hx => hφ hx
  have hell0 (g : GeneralLinear n K) (hg : IsRegularElliptic g) : Θs g = 0 := by
    obtain ⟨h, hh, hU⟩ := hdense g hg _ (hΘsloc g hg.isRegularSemisimple)
    rw [← (hh : Θs h = Θs g)]
    exact hU0 h hU
  apply hf₁
  rw [hsum f₁]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : f₁ x = 0
  · simp [hx]
  · simp [hell0 x (hf₁ell x hx)]

end

end Langlands.BaseChange
