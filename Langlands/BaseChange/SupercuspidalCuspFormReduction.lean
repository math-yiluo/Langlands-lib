import Langlands.BaseChange.SupercuspidalCuspFormStatement
import Langlands.BaseChange.SupercuspidalCuspFormSmallRank
import Langlands.BaseChange.DeterminantWindowOrbitalIntegral
import Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbitalStatement
import Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction
import Langlands.JacquetLanglands.EllipticCharacterNearOneStatement
import Langlands.Representation.Character.WeightedTest

/-!
# Supercuspidal cusp-form pseudo-coefficients from the local elliptic orbital formula

`SupercuspidalCuspFormReductionStatement` is the implication
`SupercuspidalCoefficientEllipticOrbitalStatement → EllipticCharacterNearOneStatement →
SupercuspidalCuspFormStatement`, and `supercuspidalCuspFormReduction` proves it. Rank zero is
`exists_supercuspidalCuspForm_of_rank_le_one`. In positive rank the test function is the cut-off
coefficient `c(s)⁻¹ φ` of `SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient`. The near-one
statement, applied to a square-integrable real-power twist of `π`, gives a neighbourhood `U₀` of
`1` and a constant `c ≠ 0` that is the character value of the twist at every regular elliptic
element of `U₀`. The neighbourhood of the conclusion is the inverse image under inversion of `U₀`
intersected with the set of determinant order zero. For a regular elliptic `γ` in that
neighbourhood, `γ⁻¹` is regular elliptic, lies in `U₀` and has determinant order zero, so
`Θ_π(γ⁻¹) = c ≠ 0`; the elliptic orbital formula with `E = F` and the determinant-window
comparison `determinantWindowOrbitalIntegral` give `vol · O_γ(f) = Θ_π(γ⁻¹)`, so `O_γ(f) ≠ 0`
there. Nothing is claimed for regular elliptic elements outside this neighbourhood, even those of
determinant order zero. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis QuotientIntegration TraceFormula JacquetLanglands
open _root_.Polynomial

universe u uV

section Inverse

variable {F : Type u} [Field F] {n : ℕ}

/-- The mirror of an irreducible polynomial over a field is irreducible. -/
theorem irreducible_mirror {p : F[X]} (hp : Irreducible p) : Irreducible p.mirror := by
  have hunit : ∀ q : F[X], IsUnit q.mirror ↔ IsUnit q := by
    intro q
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.isUnit_iff_degree_eq_zero]
    by_cases hq : q = 0
    · simp [hq]
    · have hq' : q.mirror ≠ 0 := mt Polynomial.mirror_eq_zero.mp hq
      rw [Polynomial.degree_eq_natDegree hq', Polynomial.degree_eq_natDegree hq,
        Polynomial.mirror_natDegree]
  refine irreducible_iff.mpr ⟨fun h => hp.not_isUnit ((hunit p).mp h), fun a b hab => ?_⟩
  have hp' : p = a.mirror * b.mirror := by
    rw [← Polynomial.mirror_mul_of_domain, ← hab, Polynomial.mirror_mirror]
  rcases hp.isUnit_or_isUnit hp' with h | h
  · exact Or.inl ((hunit a).mp h)
  · exact Or.inr ((hunit b).mp h)

/-- In characteristic zero, the inverse of a regular elliptic element of `GL_n(F)` is regular
elliptic: its characteristic polynomial is a unit multiple of the mirror of that of `γ`. -/
theorem isRegularElliptic_inv [CharZero F] {γ : GeneralLinear n F} (h : IsRegularElliptic γ) :
    IsRegularElliptic γ⁻¹ := by
  have hinv : ((γ⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      (γ : Matrix (Fin n) (Fin n) F)⁻¹ := Matrix.coe_units_inv γ
  have hdet : (γ : Matrix (Fin n) (Fin n) F).det ≠ 0 := γ.det_ne_zero
  have hcoeff : (γ : Matrix (Fin n) (Fin n) F).charpoly.coeff 0 ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hmir : (γ : Matrix (Fin n) (Fin n) F).charpoly.mirror =
      (γ : Matrix (Fin n) (Fin n) F).charpoly.reverse := by
    rw [Polynomial.mirror, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hcoeff), pow_zero,
      mul_one]
  have hu : IsUnit ((-1 : F[X]) ^ Fintype.card (Fin n) *
      Polynomial.C (Ring.inverse (γ : Matrix (Fin n) (Fin n) F).det)) :=
    ((isUnit_neg_one (α := F[X])).pow _).mul
      (Polynomial.isUnit_C.mpr (Ne.isUnit (by rw [Ring.inverse_eq_inv]; exact inv_ne_zero hdet)))
  have hirr : Irreducible ((γ⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).charpoly := by
    rw [hinv, Matrix.charpoly_inv _ (Units.isUnit γ), ← Matrix.reverse_charpoly, ← hmir,
      irreducible_isUnit_mul hu]
    exact irreducible_mirror h.2
  exact ⟨hirr.separable, hirr⟩

end Inverse

section Twist

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A character value of a twist `χ ⊗ ρ` at a point of the open kernel of `χ` is a character
value of `ρ`: near such a point, multiplying test functions by `χ` does nothing. -/
theorem hasCharacterValue_of_twist (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G))
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (htw : IsAdmissible (twist χ ρ))
    {g : G} (hg : χ g = 1) {c : ℂ} (h : HasCharacterValue (twist χ ρ) htw g c) :
    HasCharacterValue ρ hρ g c := by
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
  refine ⟨U ∩ χ.ker, hU.inter hχ, ⟨hgU, hg⟩, fun f hsupp => ?_⟩
  have hw : Character.weightedTest χ hloc f = f := by
    apply Subtype.ext
    funext x
    change (χ x : ℂ) * f x = f x
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have hxk : χ x = 1 := (hsupp hx).2
      rw [hxk, Units.val_one, one_mul]
  have htr := Character.distribution_twist_weightedTest μ ρ hρ χ hloc htw f
  rw [hw] at htr
  rw [← htr]
  exact hf f (hsupp.trans Set.inter_subset_left)

end Twist

section NearOne

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Given `EllipticCharacterNearOneStatement`, the character of an irreducible supercuspidal
representation `π` of `GL_n(F)`, `0 < n`, has one nonzero value `Θ` at the inverses of all
regular elliptic elements of determinant order zero near `1`. The statement is applied to the
square-integrable twist `|det|^t ⊗ π`, whose character agrees with that of `π` on `|det| = 1`. -/
theorem exists_characterValue_inv_ne_zero [CharZero F]
    (hnear : EllipticCharacterNearOneStatement.{u, uV}) (hn : 0 < n)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (hirr : π.IsIrreducible) (hsc : GeneralLinear.IsSupercuspidal π) :
    ∃ Θ : ℂ, Θ ≠ 0 ∧ ∃ U ∈ nhds (1 : GeneralLinear n F), ∀ γ ∈ U, IsRegularElliptic γ →
      SupercuspidalCutoff.detOrd γ = 0 ∧ HasCharacterValue π hπ γ⁻¹ Θ := by
  obtain ⟨t, hQirr, hQsq⟩ := exists_isSquareIntegrable_realPowerTwist hn π hirr hsc
  set D := (LocalFieldData.ofInstances F).determinantNorm n with hD
  have hQadm := hQsq.isAdmissible
  obtain ⟨c, hc, U₀, hU₀, hval⟩ :=
    hnear F n V (realPowerTwist D t π) hQadm hQirr hQsq.isEssentiallySquareIntegrable
  have hDker : IsOpen (D.ker : Set (GeneralLinear n F)) :=
    (⟨⟩ : LocalFieldData F).isOpen_ker_determinantNorm n
  have hK : IsOpen {g : GeneralLinear n F | SupercuspidalCutoff.detOrd g = 0} :=
    SupercuspidalCutoff.isLocallyConstant_detOrd.isOpen_fiber 0
  refine ⟨c, hc, (fun g => g⁻¹) ⁻¹' U₀ ∩ {g | SupercuspidalCutoff.detOrd g = 0}, ?_, ?_⟩
  · refine Filter.inter_mem ?_ (hK.mem_nhds SupercuspidalCutoff.detOrd_one)
    exact continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hU₀)
  · rintro γ ⟨hγU, hγ0⟩ hγ
    refine ⟨hγ0, ?_⟩
    have hQval := hval γ⁻¹ hγU (isRegularElliptic_inv hγ)
    have hker : γ⁻¹ ∈ D.ker := (SupercuspidalCutoff.mem_ker_determinantNorm_iff γ⁻¹).mpr
      (by rw [SupercuspidalCutoff.detOrd_inv, hγ0, neg_zero])
    exact hasCharacterValue_of_twist (realPowerCharacter D t)
      (isOpen_ker_realPowerCharacter D hDker t) π hπ hQadm
      (ker_le_realPowerCharacter_ker D t hker) hQval

end NearOne

section Main

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The reduction: the local elliptic orbital formula for cut-off supercuspidal coefficients
(`SupercuspidalCoefficientEllipticOrbitalStatement`, used with `E = F`, `σ = 1`, `l = 1` and
the identity intertwiner) and the nonvanishing of elliptic characters near the identity
(`EllipticCharacterNearOneStatement`) imply `SupercuspidalCuspFormStatement`. -/
def SupercuspidalCuspFormReductionStatement : Prop :=
  SupercuspidalCoefficientEllipticOrbitalStatement.{u, u, uV} →
    EllipticCharacterNearOneStatement.{u, uV} → SupercuspidalCuspFormStatement.{u, uV}

/-- **Reduction to the local elliptic orbital formula and the character near `1`.** -/
theorem supercuspidalCuspFormReduction : SupercuspidalCuspFormReductionStatement.{u, uV} := by
  intro hSCEO hnear F _ _ _ _ _ n
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr hsc χ hχ μ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact exists_supercuspidalCuspForm_of_rank_le_one π hπ χ μ (Nat.zero_le 1) hirr hχ
  -- The cut-off coefficient of `SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient`.
  let := hirr
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F))
    π.asModule
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  obtain ⟨ℓ₀, hℓ₀, -, hℓ₀s⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    π hsc.1.1 ⊥ (a := s) (by
      change s ∉ (⊥ : Submodule ℂ V)
      simpa only [Submodule.mem_bot] using hs)
  let ℓ := SupercuspidalCutoff.formDual π ℓ₀ χ μ hn hsc hℓ₀ s
  have hℓ : IsSmoothVector π.dual ℓ :=
    SupercuspidalCutoff.isSmoothVector_formDual π ℓ₀ χ μ hn hsc hℓ₀ hχ s
  have hI := SupercuspidalCutoff.integral_cutoff_formDual_ne_zero π ℓ₀ χ μ hn hsc hℓ₀ hχ s hℓ₀s
  obtain ⟨c, hc⟩ := SupercuspidalCutoff.exists_integratedAction_cutoff_self μ π ℓ hn hsc hirr hℓ hχ
  have hcs : c s ≠ 0 := by
    intro h0
    have h := Hecke.integratedAction_dual μ π hsc.1.1
      (SupercuspidalCutoff.cutoff π ℓ hn hsc hℓ s) s ℓ
    rw [hc, h0, zero_smul, map_zero] at h
    exact hI h.symm
  let φ := SupercuspidalCutoff.cutoff π ℓ hn hsc hℓ s
  have hφtr : Character.distribution μ π hsc.1 φ = c s :=
    SupercuspidalCutoff.distribution_cutoff_self μ π ℓ hn hsc hℓ hc hs
  let f : SchwartzBruhat (GeneralLinear n F) := (c s)⁻¹ • φ
  have hf1 : Character.distribution μ π hπ f = 1 := by
    change Character.distribution μ π hsc.1 ((c s)⁻¹ • φ) = 1
    rw [map_smul, hφtr, smul_eq_mul, inv_mul_cancel₀ hcs]
  have hf0 : ∀ (V' : Type uV) [AddCommGroup V'] [Module ℂ V']
      (π' : Representation ℂ (GeneralLinear n F) V') (hπ' : IsAdmissible π'),
      π'.IsIrreducible → HasCentralCharacterRep π' χ → IsEmpty (π'.Equiv π) →
      Character.distribution μ π' hπ' f = 0 := by
    intro V' _ _ π' hπ' hirr' hχ' hne
    change Character.distribution μ π' hπ' ((c s)⁻¹ • φ) = 0
    rw [map_smul, SupercuspidalCutoff.distribution_cutoff_eq_zero μ π ℓ hn hsc hirr hℓ hχ π' hπ'
      hirr' hχ' hne s, smul_zero]
  refine ⟨f, (SupercuspidalCutoff.hasVanishingConstantTerms_cutoff π ℓ hn hsc hℓ s).const_mul
    (c s)⁻¹, ⟨hχ, hf1, fun V' _ _ π' hπ' hirr' _ hχ' hne => hf0 V' π' hπ' hirr' hχ' hne⟩, hf0, ?_⟩
  -- The orbital integrals near `1`.
  obtain ⟨Θ, hΘ, U, hU, hUval⟩ := exists_characterValue_inv_ne_zero hnear hn π hπ hirr hsc
  refine ⟨U, hU, fun γ hγU hγ μγ _ _ νγ hν => ?_⟩
  obtain ⟨hγ0, hval⟩ := hUval γ hγU hγ
  let A : SigmaIntertwiner (1 : F ≃ₐ[F] F) n π :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ V)
      (fun g => LinearMap.ext fun v => by simp [entrywiseAut_one_apply])
  have hA : A.toLinearMap = 1 := rfl
  have hAs : A.symm.toLinearMap = 1 := rfl
  have hassoc : IsNormAssociated (1 : F ≃ₐ[F] F) 1 γ γ := by
    refine ⟨1, ?_⟩
    rw [inv_one, one_mul, mul_one, cyclicNorm_succ, cyclicNorm_zero, one_mul, pow_zero,
      entrywiseAut_one_apply]
    ext i j
    simp
  have hφ : ∀ x : GeneralLinear n F,
      φ x = determinantWindow F (n * 1) x * (ℓ : Module.Dual ℂ V) (π x⁻¹ s) := by
    intro x
    classical
    rw [Nat.mul_one, determinantWindow_self_apply, SupercuspidalCutoff.cutoff_apply,
      SupercuspidalCutoff.cutoffFun, Set.indicator_apply]
    simp only [PeriodicWindow.mem_window, zero_add]
    split_ifs <;> simp [SupercuspidalCutoff.coeff]
  have hΘ' : HasTwistedCharacterValue π hsc.1 A.symm.toLinearMap γ⁻¹ Θ := by
    rw [hAs, hasTwistedCharacterValue_one_iff]
    exact hval
  obtain ⟨hsupp, hint⟩ := hSCEO F F (1 : F ≃ₐ[F] F) 1 n isCyclicAlgebra_one hn π hsc hirr A μ s
    ⟨ℓ, hℓ⟩ φ hφ γ γ hassoc hγ Θ hΘ'
  rw [hA, twistedDistribution_one, hφtr] at hint
  have hpt : ∀ x : GeneralLinear n F,
      determinantWindow F n x * (f : GeneralLinear n F → ℂ) (x⁻¹ * γ * x) =
        (c s)⁻¹ * (determinantWindow F (n * 1) x *
          (ℓ : Module.Dual ℂ V) (π (x⁻¹ * γ * entrywiseAut (1 : F ≃ₐ[F] F) n x)⁻¹ s)) := by
    intro x
    have hy : SupercuspidalCutoff.detOrd (x⁻¹ * γ * x) = 0 := by
      rw [SupercuspidalCutoff.detOrd_mul, SupercuspidalCutoff.detOrd_mul,
        SupercuspidalCutoff.detOrd_inv, hγ0]
      ring
    have hmem : x⁻¹ * γ * x ∈ PeriodicWindow.window SupercuspidalCutoff.detOrd n 0 := by
      rw [PeriodicWindow.mem_window, hy]
      constructor <;> omega
    change determinantWindow F n x * ((c s)⁻¹ * SupercuspidalCutoff.cutoffFun π ℓ s
      (x⁻¹ * γ * x)) = _
    rw [SupercuspidalCutoff.cutoffFun, Set.indicator_of_mem hmem, Nat.mul_one,
      entrywiseAut_one_apply]
    simp only [SupercuspidalCutoff.coeff]
    ring
  have hcomp : HasCompactSupport fun x : GeneralLinear n F =>
      determinantWindow F n x * (f : GeneralLinear n F → ℂ) (x⁻¹ * γ * x) := by
    rw [funext hpt]
    exact hsupp.mul_left (f := fun _ => (c s)⁻¹)
  have hwin := determinantWindowOrbitalIntegral γ μ μγ νγ hn hν (f : GeneralLinear n F → ℂ)
    f.2.1.continuous hcomp
  rw [funext hpt, integral_const_mul, hint, mul_comm Θ, ← mul_assoc, inv_mul_cancel₀ hcs,
    one_mul] at hwin
  intro hO
  rw [hO, smul_zero] at hwin
  exact hΘ hwin

end Main

end Langlands.BaseChange
