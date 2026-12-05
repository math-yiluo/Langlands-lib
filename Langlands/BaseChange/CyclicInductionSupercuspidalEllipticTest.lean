import Langlands.BaseChange.CyclicInductionEllipticTestSupport
import Langlands.BaseChange.CyclicInductionLocalizedTests
import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingReduction
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Character.WeightedTest

/-!
# Elliptic test functions for cyclic automorphic induction of a supercuspidal representation

This file proves `CyclicInductionSupercuspidalEllipticTestStatement` (Henniart–Herb 1995, 7.7):
for an irreducible supercuspidal representation `τ` of `GL_m(E)`, `E/F` cyclic of degree `d`,
there are matching test functions `φ` on `GL_{md}(F)` and `f` on `GL_m(E)` supported in the
regular elliptic, projectively strongly regular elements, with `tr (τ ∘ σ₀^k)(f)` equal to one
nonzero number for every `k < d`. A point `δ` of `ellipticTestLocus b m` where the sum of the
conjugate characters does not vanish is found locally: Schur orthogonality for a windowed matrix
coefficient of a unitary real power twist of `τ` makes the sum of the traces of the twisted
conjugates nonzero on that coefficient, and elliptic trace determination moves this to a test
function supported in the regular elliptic set. The functions are the localized matching tests of
`exists_localizedKappaMatchingTests` near `δ` and its Galois conjugates. No global trace formula
enters the proof.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands Filter
open scoped _root_.Topology

universe u v uW

/-- **Elliptic test functions for an irreducible supercuspidal representation** (Henniart–Herb
1995, §7.7). Let `Θ` be a character function of `τ` and `S(x) = ∑_{k < d} Θ(σ₀^k x)`. Twisting
`τ` by a real power of `|det|` makes it unitary. For a windowed matrix coefficient `f` of the
twist, Schur orthogonality gives the trace of each twisted conjugate on `f` as one nonzero
number or zero, the first case occurring for `k = 0`, so the sum of these traces is nonzero.
The orbital integrals of `f` vanish off the elliptic set, so elliptic trace determination gives
a test function supported in the regular elliptic set with nonzero trace sum. Undoing the twist,
`S(t₀) ≠ 0` at some regular elliptic `t₀`, and, `S` being locally constant there,
`S(δ) ≠ 0` for some `δ` in `ellipticTestLocus b m`. The localized matching tests near `δ` and
its conjugates, with supports on which each `Θ ∘ σ₀^k` is constant, give `φ` and `f = ∑ i, f i` with
`tr (τ ∘ σ₀^k)(f) = c · S(δ)` for every `k < d`. -/
theorem cyclicInductionSupercuspidalEllipticTest :
    CyclicInductionSupercuspidalEllipticTestStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ hm κ _ hκ b e₀ he₀ hfix W _ _ τ hτ hirr
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have _ : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear m E) := borel _
  have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  intro μG _ μH _
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hd : 0 < d := hσ.pos
  have : NeZero d := ⟨hd.ne'⟩
  let V := ellipticTestLocus b m
  have hVo : IsOpen V := isOpen_ellipticTestLocus b m
  -- the entrywise Galois action
  let s : ℕ → GeneralLinear m E → GeneralLinear m E := fun k => entrywiseAut (σ₀ ^ k) m
  have hscont (k : ℕ) : Continuous (s k) :=
    (TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ k) m).continuous
  have hsV (k : ℕ) {x : GeneralLinear m E} (hx : x ∈ V) : s k x ∈ V :=
    entrywiseAut_mem_ellipticTestLocus b _ hx
  have hadm (k : ℕ) : IsAdmissible (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv τ (TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ k) m)
      hτ.1
  -- a character function of `τ`, locally constant near regular semisimple elements
  obtain ⟨Θ, hΘ, hΘloc⟩ := characterLocalIntegrability E m τ hτ.1 hirr
  have hΘsloc (k : ℕ) {x : GeneralLinear m E} (hx : x ∈ V) :
      ∀ᶠ y in 𝓝 x, Θ (s k y) = Θ (s k x) :=
    ((hscont k).tendsto x).eventually
      (hΘloc (s k x) (properties_of_mem_ellipticTestLocus hσ b (hsV k hx)).1.1)
  let S : GeneralLinear m E → ℂ := fun x => ∑ k : Fin d, Θ (s k x)
  -- a regular elliptic point at which the sum of the conjugate characters does not vanish
  obtain ⟨t₀, ht₀, ht₀S⟩ : ∃ t₀, IsRegularElliptic t₀ ∧ S t₀ ≠ 0 := by
    obtain ⟨t, hτui, hτusc, ⟨Bu⟩⟩ := exists_unitary_realPowerTwist τ hm hirr hτ
    set χ := realPowerCharacter ((LocalFieldData.ofInstances E).determinantNorm m) t with hχ
    have hχs (k : ℕ) (g : GeneralLinear m E) : χ (entrywiseAut (σ₀ ^ k) m g) = χ g :=
      realPowerCharacter_determinantNorm_entrywiseAut (σ₀ ^ k) m t g
    have hdetker : IsOpen
        (((LocalFieldData.ofInstances E).determinantNorm m).ker : Set (GeneralLinear m E)) :=
      (LocalFieldData.ofInstances E).isOpen_ker_determinantNorm m
    have hker : IsOpen (χ.ker : Set (GeneralLinear m E)) :=
      isOpen_ker_realPowerCharacter _ hdetker t
    have hloc : IsLocallyConstant fun g : GeneralLinear m E => (χ g : ℂ) :=
      (isLocallyConstant_of_isOpen_character_ker χ hker).comp (fun z : ℂˣ => (z : ℂ))
    let τu := realPowerTwist ((LocalFieldData.ofInstances E).determinantNorm m) t τ
    -- the Galois conjugates of the unitary twist `τu`
    let ρ : Fin d → Representation ℂ (GeneralLinear m E) W :=
      fun k => τu.comp (entrywiseAut (σ₀ ^ (k : ℕ)) m).toMonoidHom
    have hscρ (k : Fin d) : GeneralLinear.IsSupercuspidal (ρ k) :=
      isSupercuspidal_comp_entrywiseAut (σ := σ₀ ^ (k : ℕ)) (P := τu) hτusc
    have hirrρ (k : Fin d) : (ρ k).IsIrreducible :=
      (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τu _).2 hτui
    have hρ (k : Fin d) :
        ρ k = twist χ (τ.comp (entrywiseAut (σ₀ ^ (k : ℕ)) m).toMonoidHom) := by
      ext g w
      change ((χ (entrywiseAut (σ₀ ^ (k : ℕ)) m g) : ℂ) •
          τ (entrywiseAut (σ₀ ^ (k : ℕ)) m g)) w =
        ((χ g : ℂ) • τ (entrywiseAut (σ₀ ^ (k : ℕ)) m g)) w
      rw [hχs]
    -- a windowed coefficient of `ρ 0` whose orbital integrals vanish off the elliptic set and
    -- on which the sum of the traces of the `ρ k` does not vanish
    obtain ⟨f, hfell, hfsum⟩ : ∃ f : SchwartzBruhat (GeneralLinear m E),
        OrbitalIntegralsVanishOffElliptic μH (f : GeneralLinear m E → ℂ) ∧
        ∑ k : Fin d, (fun _ => (1 : ℂ)) k *
          Character.distribution μH (ρ k) (hscρ k).1 f ≠ 0 := by
      let _ := centralQuotientMeasurableSpace E m
      have _ := centralQuotientBorelSpace E m
      have hk : 0 < m * d := Nat.mul_pos hm hd
      have hfr : Module.finrank F E = d := hσ.2.1
      let zG : Fˣ := uniformizerUnit F
      let zH : Eˣ := Units.map (algebraMap F E : F →* E) zG
      have hzH : determinantNormOrder F (GeneralLinear.scalar zH : GeneralLinear m E) =
          ((m * d : ℕ) : ℤ) := by
        rw [← baseChange_scalar, determinantNormOrder_baseChange_scalar_uniformizer, hfr]
      -- a common character of the `ρ k` on the powers of the scalar `zH`
      have hτusq : JacquetLanglands.IsSquareIntegrable τu :=
        isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal hm τu hτui hτusc ⟨Bu⟩
      obtain ⟨μZ, _⟩ := exists_isHaarMeasure_centralQuotient E m
      obtain ⟨cc, -⟩ := (hτusq μZ).2
      obtain ⟨χz, hχz⟩ := exists_zpowers_character_comp_entrywiseAut σ₀ τu cc zG
      -- the formal degree of `ρ 0` for the window measure
      have _ := normDeterminantWindowMeasure_isHaarMeasure (K := F) hm hk zH hzH μH
      let k₀ : Fin d := ⟨0, hd⟩
      let B₀ : InvariantPositiveForm (ρ k₀) := invariantPositiveFormComp Bu _
      have hsq₀ : JacquetLanglands.IsSquareIntegrable (ρ k₀) :=
        isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal hm (ρ k₀) (hirrρ k₀) (hscρ k₀)
          ⟨B₀⟩
      obtain ⟨δ₀, hδ₀⟩ := exists_isCentralFormalDegree E m
        (normDeterminantWindowMeasure (K := F) (m * d) μH) (ρ k₀) hsq₀ (hirrρ k₀)
      -- the coefficient
      have hWnt : Nontrivial W := by
        have : IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear m E)) τ.asModule :=
          (Representation.irreducible_iff_isSimpleModule_asModule τ).mp hirr
        exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear m E)) τ.asModule
      obtain ⟨u, hu⟩ := exists_ne (0 : W)
      let ℓ : SmoothDual (ρ k₀) := B₀.toSmoothDual (hscρ k₀).1.1 u
      obtain ⟨f, hf, hfc⟩ := supercuspidalWindowCoefficientCuspForm F E m hm (ρ k₀) (hscρ k₀)
        (m * d) (fun _ => 1) (IsLocallyConstant.const 1) u ℓ
      have hf' : ∀ g, f g = determinantWindow F (m * d) g * ℓ.val (ρ k₀ g⁻¹ u) := fun g => by
        rw [hf g]
        simp only [mul_one]
      -- its traces, by Schur orthogonality
      have hc₀ : Character.distribution μH (ρ k₀) (hscρ k₀).1 f =
          (δ₀ : ℂ)⁻¹ * B₀.inner u u := by
        rw [← twistedDistribution_one]
        have h := twistedDistribution_normWindowCoefficient (K := F) (ρ k₀) (hscρ k₀).1 1 u ℓ
          (m * d) μH δ₀ hδ₀ f hf'
        rw [h, Module.End.one_apply]
        rfl
      have hc₀ne : (δ₀ : ℂ)⁻¹ * B₀.inner u u ≠ 0 :=
        mul_ne_zero (inv_ne_zero (by exact_mod_cast hδ₀.1.ne'))
          (InvariantPositiveForm.inner_self_ne_zero B₀ hu)
      have htr (k : Fin d) : Character.distribution μH (ρ k) (hscρ k).1 f =
          if Nonempty ((ρ k₀).Equiv (ρ k)) then (δ₀ : ℂ)⁻¹ * B₀.inner u u else 0 := by
        split_ifs with he
        · obtain ⟨e⟩ := he
          rw [← hc₀, Character.distribution_eq_of_equiv μH (hscρ k₀).1 (hscρ k).1 e]
        · have h0 := integratedAction_normWindowCoefficient_eq_zero (K := F) hm hk zH hzH
            (ρ k₀) (hscρ k₀) (hirrρ k₀) (ρ k) (hscρ k).1.1 (hirrρ k) (not_nonempty_iff.mp he)
            χz (hχz (k₀ : ℕ)) (hχz (k : ℕ)) μH u ℓ f hf'
          rw [← twistedDistribution_one]
          have h := twistedDistribution_eq_of_integratedAction μH (ρ k) (hscρ k).1 1 f 0 0 0
            (fun x => by rw [h0]; simp)
          rw [h]
          simp
      refine ⟨f, cuspFormOrbitalVanishing E m hm μH f hfc, ?_⟩
      simp only [one_mul, htr]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_ne_zero ?_ hc₀ne
      have hmem : k₀ ∈ Finset.univ.filter (fun k => Nonempty ((ρ k₀).Equiv (ρ k))) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨Representation.Equiv.refl _⟩⟩
      exact_mod_cast (Finset.card_pos.2 ⟨k₀, hmem⟩).ne'
    -- elliptic trace determination gives an elliptic test with nonzero trace sum
    obtain ⟨φ₀, hφ₀ell, hφ₀⟩ : ∃ φ₀ : SchwartzBruhat (GeneralLinear m E),
        IsEllipticSupported (φ₀ : GeneralLinear m E → ℂ) ∧
        ∑ k : Fin d, (fun _ => (1 : ℂ)) k *
          Character.distribution μH (ρ k) (hscρ k).1 φ₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hfsum (ellipticTraceDetermination E m hm μH (Fin d) (fun _ => W) ρ
        (fun k => (hscρ k).1) hirrρ (fun _ => 1) hcon f hfell)
    -- the twisted test and the character functions of the conjugates of `τ`
    let ψ := Character.weightedTest χ hloc φ₀
    have hΘk (k : ℕ) := hΘ.comp_entrywiseAut (σ₀ ^ k) (hadm k)
    have key (k : ℕ) (ρ' : Representation ℂ (GeneralLinear m E) W) (hρ' : IsAdmissible ρ')
        (he : ρ' = twist χ (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom)) :
        Character.distribution μH ρ' hρ' φ₀ = ∫ x, ψ x * Θ (s k x) ∂μH := by
      subst he
      rw [Character.distribution_twist_weightedTest μH _ (hadm k) χ hloc hρ' φ₀]
      exact (hΘk k μH).2 ψ
    have hint (k : Fin d) : Integrable (fun x => ψ x * Θ (s k x)) μH :=
      (hΘk k μH).1.integrable_smul_left_of_hasCompactSupport ψ.locallyConstant.continuous
        ψ.hasCompactSupport
    by_contra hcon
    push Not at hcon
    apply hφ₀
    have hsumeq : ∑ k : Fin d, (fun _ => (1 : ℂ)) k *
          Character.distribution μH (ρ k) (hscρ k).1 φ₀ =
        ∑ k : Fin d, ∫ x, ψ x * Θ (s k x) ∂μH :=
      Finset.sum_congr rfl fun k _ => by rw [one_mul]; exact key k (ρ k) (hscρ k).1 (hρ k)
    rw [hsumeq, ← integral_finsetSum _ fun k _ => hint k]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change ∑ k : Fin d, ψ x * Θ (s k x) = 0
    rw [← Finset.mul_sum]
    by_cases hx : φ₀ x = 0
    · simp [ψ, hx]
    · exact mul_eq_zero_of_right _ (hcon x (hφ₀ell x hx))
  -- a point of `V` near `t₀` at which the sum of the conjugate characters does not vanish
  obtain ⟨δ, hδV, hδS⟩ : ∃ δ ∈ V, S δ ≠ 0 := by
    have hreg (k : ℕ) : IsRegularSemisimple (s k t₀) := by
      change (entrywiseAut (σ₀ ^ k) m t₀ : Matrix (Fin m) (Fin m) E).charpoly.Separable
      rw [charpoly_entrywiseAut]
      exact ht₀.1.map
    have hN : ∀ᶠ y in 𝓝 t₀, S y = S t₀ := by
      have h : ∀ᶠ y in 𝓝 t₀, ∀ k : Fin d, Θ (s k y) = Θ (s k t₀) :=
        Filter.eventually_all.2 fun k => ((hscont k).tendsto t₀).eventually (hΘloc _ (hreg k))
      filter_upwards [h] with y hy
      exact Finset.sum_congr rfl fun k _ => hy k
    obtain ⟨δ, hδN, hδV⟩ := exists_mem_ellipticTestLocus hσ b hm ht₀ hN
    have hδN' : S δ = S t₀ := hδN
    exact ⟨δ, hδV, hδN' ▸ ht₀S⟩
  -- the localized matching tests near `δ` and its conjugates
  have hι : IsRegularElliptic (restrictionEmbedding b m δ) := hδV.1
  let U : Set (GeneralLinear (m * d) F) :=
    {g | IsRegularElliptic g ∧ Matrix.trace (g : Matrix (Fin (m * d)) (Fin (m * d)) F) ≠ 0}
  have hUo : IsOpen U := by
    have := LocalFieldTopology.t2Space F
    exact (isOpen_regularElliptic F (m * d)).inter
      (isOpen_ne_fun (continuous_trace_val F _) continuous_const)
  let U' : Fin d → Set (GeneralLinear m E) := fun i =>
    interior (V ∩ {x | ∀ k : Fin d, Θ (s k x) = Θ (s k (s i δ))})
  have hU'γ (i : Fin d) : s i δ ∈ U' i := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.inter_mem (hVo.mem_nhds (hsV i hδV))
      (Filter.eventually_all.2 fun k => hΘsloc k (hsV i hδV))
  obtain ⟨φ, f, a₀, -, -, hmatch, hφU, hfU, ha₀, -, hfint⟩ :=
    exists_localizedKappaMatchingTests b κ hσ hκ he₀ hfix hι μG μH U U' hUo ⟨hι, hδV.2.2⟩
      (fun _ => isOpen_interior) hU'γ
  -- the integrals of the `f i` agree
  have hfi (i : Fin d) : Integrable (fun x => f i x) μH :=
    (f i).locallyConstant.continuous.integrable_of_hasCompactSupport (f i).hasCompactSupport
  set c : ℂ := ∫ x, f ⟨0, hd⟩ x ∂μH with hc
  have hΔ : star (inductionTransferFactor b κ σ₀ e₀ δ) ≠ 0 := by
    intro h0
    apply ha₀
    rw [← hfint ⟨0, hd⟩, h0, mul_zero]
  have hfc (i : Fin d) : ∫ x, f i x ∂μH = c :=
    mul_right_cancel₀ hΔ ((hfint i).trans (hfint ⟨0, hd⟩).symm)
  have hc0 : c ≠ 0 := by
    intro h0
    apply ha₀
    rw [← hfint ⟨0, hd⟩, ← hc, h0, zero_mul]
  -- reindexing the conjugates
  have hpow (n : ℕ) : σ₀ ^ (n % d) = σ₀ ^ n := by
    rw [← hσ.2.2.2.1]
    exact pow_mod_orderOf σ₀ n
  have hreindex (k : ℕ) (hk : k < d) : ∑ i : Fin d, Θ (s k (s i δ)) = S δ := by
    have h1 (i : Fin d) : s k (s i δ) = s ((⟨k, hk⟩ + i : Fin d) : ℕ) δ := by
      change entrywiseAut (σ₀ ^ k) m (entrywiseAut (σ₀ ^ (i : ℕ)) m δ) =
        entrywiseAut (σ₀ ^ ((⟨k, hk⟩ + i : Fin d) : ℕ)) m δ
      rw [← entrywiseAut_mul_apply, ← pow_add, Fin.val_add, Fin.val_mk, hpow]
    simp only [h1]
    exact Equiv.sum_comp (Equiv.addLeft (⟨k, hk⟩ : Fin d)) (fun j => Θ (s j δ))
  -- the traces
  have hsum (x : GeneralLinear m E) :
      (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) x = ∑ i, f i x := by
    simp only [Submodule.coe_sum, Finset.sum_apply]
  have key (k : ℕ) (hk : k < d) (ρ' : Representation ℂ (GeneralLinear m E) W)
      (hρ' : IsAdmissible ρ') (hΘ' : IsCharacterFunction ρ' hρ' (fun x => Θ (s k x))) :
      Character.distribution μH ρ' hρ' (∑ i, f i) = c * S δ := by
    rw [(hΘ' μH).2]
    have hpt (x : GeneralLinear m E) :
        (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) x * Θ (s k x) =
          ∑ i, f i x * Θ (s k (s i δ)) := by
      rw [hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : f i x = 0
      · simp [hx]
      · have hxU := interior_subset (hfU i (Function.mem_support.2 hx))
        exact congrArg (f i x * ·) (hxU.2 ⟨k, hk⟩)
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ => (hfi i).mul_const _]
    simp_rw [integral_mul_const, hfc]
    rw [← Finset.mul_sum, hreindex k hk]
  refine ⟨φ, ∑ i, f i, c * S δ, ?_, ?_, hmatch, mul_ne_zero hc0 hδS, ?_, ?_⟩
  · intro g hg
    obtain ⟨hgell, hgtr⟩ := hφU (Function.mem_support.2 hg)
    exact ⟨hgell, isProjectivelyStronglyRegular_of_trace_ne_zero hgell.1 hgtr⟩
  · intro h hh
    rw [hsum] at hh
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    exact properties_of_mem_ellipticTestLocus hσ b
      (interior_subset (hfU i (Function.mem_support.2 hi))).1
  · apply key 0 hd τ hτ.1
    have h0 : (fun x => Θ (s 0 x)) = Θ := by
      funext x
      simp [s, entrywiseAut_one_apply]
    rw [h0]
    exact hΘ
  · intro k hk hk'
    exact key k hk _ hk' (hΘ.comp_entrywiseAut (σ₀ ^ k) hk')

end Langlands.BaseChange
