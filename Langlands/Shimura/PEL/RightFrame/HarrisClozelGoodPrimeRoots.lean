import Langlands.Shimura.Unitary.HarrisCMFrameRoots
import Langlands.Shimura.Unitary.SimilitudeLocalInsertion
import Langlands.Shimura.Unitary.SimilitudeConstituentSpectrum
import Langlands.Shimura.Unitary.ClozelFrameSpectrumOrientation
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Langlands.Shimura.Unitary.HarrisScalarLocalNorm
import Langlands.Global.HeckeCharacterUnramifiedNorm
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.Galois.LambdaAdicNormPullback
import Langlands.Global.Factors.HeckeFiniteRamification

/-! # Roots of the right-frame polynomial at a good prime

At a prime `p` unramified in the CM field `F`, the complex roots of a right-frame Kottwitz
polynomial `P` of a local component `π_p` of a finite part `π_f` of the similitude group,
taken through the conjugated embedding `clozelFrameEmbedding j`, are the numbers
`q_w^{(n-1)/2} μ_w(ϖ) t` for `t` in the ordinary spectrum at the distinguished place `w`,
where `μ` is the conjugate of the Hecke character `ω ∘ N_{F/L}` and `ω` is the central
character of `π_f` on the imaginary quadratic scalars. -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzDual

open Langlands.Global AdelicFunctoriality KottwitzUnramified
open Langlands.GaloisRepresentation (residueCardinality)

section HarrisCM

variable {E F A L : Type}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F] {τ₀ : L →+* ℂ} {n : ℕ}
  {σ : SecondKindInvolution E F A}
  (C : HarrisSignatureCharts σ n (harrisCMSection E (algebraMap L F) τ₀))

local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

variable {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] (c : UnramifiedChart σ (rationalPrimePlace p) n)

/-- The residue prime of the place of `ℚ` at `p` is `p`. -/
theorem residuePrime_rationalPrimePlace' :
    residuePrime (rationalPrimePlace p) = p :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, Fact.out⟩)

/-- The residue cardinality of a place `w ∣ p` of a number field is `p ^ f_w`. -/
theorem residueCardinality_eq_pow_inertiaDegree {K : Type} [Field K] [NumberField K]
    (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    residueCardinality w.1 = p ^ inertiaDegree w := by
  have : w.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := w.2
  rw [Langlands.GaloisRepresentation.residueCardinality_eq_pow_of_liesOver
    (rationalPrimePlace p) w.1]
  congr 1
  change Ideal.absNorm (rationalPrimePlace p).asIdeal = p
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, card_quot_rationalPrimePlace p]

/-- The positive square root of `p` raised to `f_w k` is `q_w ^ (k / 2)`. -/
theorem complexSqrtPrime_pow_inertiaDegree_eq {K : Type} [Field K] [NumberField K]
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (k : ℕ) :
    ((complexSqrtPrime (rationalPrimePlace p)).1 : ℂ) ^ (inertiaDegree w * k) =
      (((residueCardinality w.1 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
  rw [residueCardinality_eq_pow_inertiaDegree w]
  change ((Real.sqrt (residuePrime (rationalPrimePlace p) : ℝ) : ℝ) : ℂ) ^ _ = _
  rw [residuePrime_rationalPrimePlace', ← Complex.ofReal_pow]
  congr 1
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp, Nat.cast_pow,
    ← Real.rpow_natCast (p : ℝ) (inertiaDegree w), ← Real.rpow_mul hp]
  congr 1
  push_cast
  ring

open Classical in
/-- **Roots of the right-frame polynomial through the conjugated embedding.** Let `P` over
`k` be a right-frame Kottwitz polynomial of `π` for the Harris charts at a prime `p`
unramified in `F`, let `k → ℂ` and `emb : k̄ → ℂ` over `k`, and let `χ` be a Hecke character
of `F` unramified at the distinguished place `w`. Suppose every principal-series parameter
`ξ` of `π` satisfies `emb(ξ(m(p))) = χ_w(p)⁻¹` at the common central cocharacter point
`m(p)`, and has complex base-change parameter `e` at `w`, where `e` satisfies
`conj(e) = e⁻¹`. Then for every uniformizer `ϖ` of `F_w`, the roots of `P` through the
conjugated embedding of `k → ℂ` are the numbers `q_w^{(n-1)/2} μ_w(ϖ) t` for `t` in `e`,
with `μ` the conjugate of `χ`. -/
theorem roots_map_clozelFrameEmbedding_harrisCM
    (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F)
    {k : Type*} [Field k] [Algebra k ℂ]
    {π : SmoothRep k (LocalPoints σ (rationalPrimePlace p))}
    (emb : AlgebraicClosure k →ₐ[k] ℂ)
    (m : localCocharacters E F (rationalPrimePlace p) n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ C.hodgeFunction)
        (harrisCMCentralWeight (E →+* ℝ) n))
    (χ : HeckeCharacter F) (hχ : χ.IsUnramifiedAt (harrisPlace p θ (Φ C.distinguished)).1)
    (hz : ∀ ξ : c.torus →* (AlgebraicClosure k)ˣ, c.HasPrincipalSeriesParameter π ξ →
      emb ((ξ (c.cocharPoint m) : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) =
        (((χ.finiteComponent (harrisPlace p θ (Φ C.distinguished)).1
          (primeUnit (rationalPrimePlace p) (harrisPlace p θ (Φ C.distinguished))))⁻¹ :
            ℂˣ) : ℂ))
    (e : Langlands.Unramified.Eigenvalues n)
    (hs : Langlands.Unramified.conjSpectrum e = e.map (fun t => t⁻¹))
    (he : ∀ ξ : c.torus →* (AlgebraicClosure k)ˣ, c.HasPrincipalSeriesParameter π ξ →
      c.baseChangeEigenvalues ((Units.map emb.toRingHom.toMonoidHom).comp ξ)
        (harrisPlace p θ (Φ C.distinguished)) = e)
    (sq : SqrtPrime (rationalPrimePlace p) (AlgebraicClosure k)) (P : Polynomial k)
    (hP : IsKottwitzFramePolynomial θ hΦ C.hodgeFunction
      (harrisCharts_hodgeFunction_add_conjugate hΦ C) c π sq P)
    (ϖ : (FiniteCompletion F (harrisPlace p θ (Φ C.distinguished)).1)ˣ)
    (hϖ : Valued.v (ϖ : FiniteCompletion F (harrisPlace p θ (Φ C.distinguished)).1) =
      WithZero.exp (-1 : ℤ)) :
    (P.map (clozelFrameEmbedding (algebraMap k ℂ))).roots =
      (e : Multiset ℂˣ).map fun t : ℂˣ =>
        ((((residueCardinality (harrisPlace p θ (Φ C.distinguished)).1 : ℝ) ^
            (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          ((clozelConjugateHeckeCharacter χ).finiteComponent _ ϖ : ℂ) * (t : ℂ)) := by
  have h1 := roots_map_kottwitzFramePolynomial_harrisCM C θ c hrank hunr emb.toRingHom m hm _
    hz e he sq P hP
  have hj : emb.toRingHom.comp (algebraMap k (AlgebraicClosure k)) = algebraMap k ℂ :=
    RingHom.ext fun x => emb.commutes x
  rw [hj, complexSqrtPrime_pow_inertiaDegree_eq] at h1
  rw [roots_map_clozelFrameEmbedding (algebraMap k ℂ) P e _ _ hs h1]
  congr 1
  funext t
  congr 2
  have hv : Valued.v ((primeUnit (rationalPrimePlace p) (harrisPlace p θ (Φ C.distinguished)) :
      (FiniteCompletion F (harrisPlace p θ (Φ C.distinguished)).1)ˣ) :
        FiniteCompletion F (harrisPlace p θ (Φ C.distinguished)).1) =
      Valued.v (ϖ : FiniteCompletion F (harrisPlace p θ (Φ C.distinguished)).1) := by
    rw [hϖ]
    simpa only [zpow_one] using
      valued_primeUnit_zpow (harrisPlace p θ (Φ C.distinguished)) (hunr _) 1
  rw [clozelConjugateHeckeCharacter_finiteComponent, Units.coe_star,
    Units.val_inv_eq_inv_val, inv_inv, HeckeCharacter.finiteComponent_eq_of_valued_eq χ hχ hv]

end HarrisCM

section GoodPrimes

/-- A Hecke character of a number field is unramified at every place above a rational prime
outside a finite set of primes. -/
theorem exists_finset_isUnramifiedAt_rationalPrime {K : Type} [Field K] [NumberField K]
    (χ : HeckeCharacter K) :
    ∃ S₁ : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S₁ →
      ∀ v : FinitePlacesAbove K (rationalPrimePlace p), χ.IsUnramifiedAt v.1 := by
  classical
  obtain ⟨S, hS⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt K χ
  refine ⟨S.biUnion fun v => (residueCardinality v).primeFactors,
    fun p _ hp v => hS _ fun hv => hp ?_⟩
  refine Finset.mem_biUnion.2 ⟨v.1, hv, ?_⟩
  have := v.1.isPrime
  rw [residueCardinality_eq_pow_inertiaDegree v, Nat.mem_primeFactors]
  exact ⟨Fact.out, dvd_pow_self p (Ideal.inertiaDeg_pos v.1.asIdeal (𝓞 ℚ)).ne',
    pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- An algebraically closed field of characteristic zero contains a square root of `p`. -/
theorem nonempty_sqrtPrime_algebraicClosure (K : Type) [Field K] [CharZero K] (p : ℕ)
    [Fact p.Prime] : Nonempty (SqrtPrime (rationalPrimePlace p) (AlgebraicClosure K)) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((residuePrime (rationalPrimePlace p) : ℕ) : AlgebraicClosure K) two_pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, Nat.cast_eq_zero] at hz
    exact residuePrime_ne_zero hz
  exact ⟨⟨Units.mk0 z hz0, by rw [Units.val_mk0]; exact hz⟩⟩

end GoodPrimes

section Similitude

open Langlands.GroupScheme Langlands.Global.RestrictionSplitCentre Langlands.Automorphic

variable {E F A L : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} (S : OperatorRealization F m) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance {m : ℕ} {p : Langlands.Global.FinitePlace F} (π : LocalRealization F m p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

open Classical in
/-- **Roots of the right-frame polynomial of a similitude constituent.** Let `T₀` be a
closed irreducible summand of `L²` of the unitary group whose constituent `τ_p` at a prime
`p` unramified in `F` has unramified base-change spectra equal to the spectra of the local
components of a cuspidal spectral presentation `P` with unitary form `b`. Let
`π_f ≃ π_p ⊗ π^p` be a nonzero representation of `GG(𝔸_f)` over `k → ℂ` whose central
action through the imaginary
quadratic scalars is the Hecke character `ω` of `L` on `ℂ ⊗ π_f`, with `ω` unramified at
the place `u` of `L` below the distinguished place `w`; suppose `ℂ ⊗ π_p` is irreducible
and admissible and maps nontrivially, after restriction to the unitary group, into `T₀`.
Then, given the restriction constituents, the uniqueness of the constituents of `T₀` and
the restricted spherical matching, for every right-frame Kottwitz polynomial `P'` of `π_p`
and every uniformizer `ϖ` of `F_w`, the roots of `P'` through the conjugated embedding of
`k → ℂ` are the numbers `q_w^{r/2} μ_w(ϖ) t` for `t` in the spectrum of `P` at `w`, with
`μ` the conjugate of `ω ∘ N_{F/L}`. -/
theorem roots_map_clozelFrameEmbedding_of_similitudeConstituent [CompactSpace (AdeleQuotient F)]
    (hRes : D.SimilitudeRestrictionConstituentStatement)
    (hUniq : HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement ℚ
      D.rationalUnitaryGroupScheme)
    (hMatch : D.UnitaryRestrictedSphericalMatchingStatement)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀))
    (hT₀ : HarrisClozel.IsClosedIrreducible T₀)
    (hrank : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
    {S : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{0, 0} S)
    (b : S.realization.UnitaryForm)
    (Y : ModuleCat.{0} ℂ)
    (τp : Representation ℂ
      (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))) Y)
    (hτI : τp.IsIrreducible) (hτA : Langlands.IsAdmissible τp)
    (hτf : ∃ f : τp.IntertwiningMap (T₀.toRepresentation.comp
        (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme
          (.inr (rationalPrimePlace p)))),
      Function.Injective f)
    (hτ : CentralSimpleUnitaryData.IsUnramifiedBaseChange c τp
      (fun u => P.localComponent u.1))
    {k : Type} [Field k] [Algebra k ℂ] {V : Type} [AddCommGroup V] [Module k V] [Nontrivial V]
    (πf : Representation k D.rationalInvolution.FiniteAdelicPoints V)
    (πp : SmoothRep.{0, 0, 0} k (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
    (πaway : Rep.{0} k (D.rationalInvolution.PrimeToPoints p))
    (e : πf.Equiv (Representation.tprod
      (πp.representation.comp
        (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom)
      (πaway.ρ.comp ((MonoidHom.snd _ _).comp
        (D.rationalInvolution.finiteAdelicPointsSplit p
          (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom))))
    (hπI : Representation.IsIrreducible
      ((Module.End.baseChangeHom k ℂ πp).toMonoidHom.comp πp.representation))
    (hπA : Langlands.IsAdmissible
      ((Module.End.baseChangeHom k ℂ πp).toMonoidHom.comp πp.representation))
    (hπf : ∃ f : Representation.IntertwiningMap
        ((((Module.End.baseChangeHom k ℂ πp).toMonoidHom.comp πp.representation).comp
          (D.unitaryLocalInclusion (rationalPrimePlace p)) :
            Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme
              (.inr (rationalPrimePlace p))) (ℂ ⊗[k] πp)))
        (T₀.toRepresentation.comp
          (AdelicGroupPoints.ofPlace ℚ D.rationalUnitaryGroupScheme
            (.inr (rationalPrimePlace p)))), f ≠ 0)
    (ω : HeckeCharacter L)
    (hω : ∀ (u : Langlands.Global.FinitePlace L) (y : (FiniteCompletion L u)ˣ) (v : V),
      (1 : ℂ) ⊗ₜ[k] πf (D.adelicPointsContinuousEquiv
          (D.clozelCMScalarIdeles L (finiteIdeleInclusion L u y))).2 v =
        ((ω.finiteComponent u y : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[k] v))
    (hωu : ω.IsUnramifiedAt (harrisPlace p θ ((Φ C.distinguished).comp (algebraMap L F))).1)
    (emb : AlgebraicClosure k →ₐ[k] ℂ)
    (hw : (harrisPlace p θ (Φ C.distinguished)).1 ∉ P.exceptional)
    (hI : (P.localComponent (harrisPlace p θ (Φ C.distinguished)).1).IsIrreducible)
    (hA : (P.localComponent (harrisPlace p θ (Φ C.distinguished)).1).IsAdmissible)
    (sq : SqrtPrime (rationalPrimePlace p) (AlgebraicClosure k)) (P' : Polynomial k)
    (hP' : IsKottwitzFramePolynomial θ hΦ C.hodgeFunction
      (harrisCharts_hodgeFunction_add_conjugate hΦ C) c πp sq P')
    (ϖ : (FiniteCompletion F (harrisPlace p θ (Φ C.distinguished)).1)ˣ)
    (hϖ : Valued.v (ϖ : FiniteCompletion F (harrisPlace p θ (Φ C.distinguished)).1) =
      WithZero.exp (-1 : ℤ)) :
    (P'.map (clozelFrameEmbedding (algebraMap k ℂ))).roots =
      (P.spectralSystem.eigenvalues _ hw : Multiset ℂˣ).map fun t : ℂˣ =>
        ((((residueCardinality (harrisPlace p θ (Φ C.distinguished)).1 : ℝ) ^
            ((r : ℝ) / 2) : ℝ) : ℂ) *
          ((clozelConjugateHeckeCharacter (HeckeCharacter.normComp (L := F) ω)).finiteComponent
            _ ϖ : ℂ) * (t : ℂ)) := by
  obtain ⟨m, hm⟩ := exists_embeddingCochar_eq_norm_harrisCMCentralWeight (E := E) (τ₀ := τ₀)
    (n := r + 1) θ hunr _ (frobeniusPerm_pow_fixes_harrisCMScalar C θ hrank)
  have hχ : (HeckeCharacter.normComp (L := F) ω).IsUnramifiedAt
      (harrisPlace p θ (Φ C.distinguished)).1 :=
    HeckeCharacter.normComp_isUnramifiedAt ω _ hωu
      (harrisPlaceOverRestriction (L := L) θ (Φ C.distinguished))
  have hs := conjSpectrum_eq_inv_cuspidalSpectralPresentation P b _ hw hI hA
  have h := roots_map_clozelFrameEmbedding_harrisCM C θ c hrank hunr emb m hm
    (HeckeCharacter.normComp (L := F) ω) hχ ?hz (P.spectralSystem.eigenvalues _ hw) hs ?he sq
    P' hP' ϖ hϖ
  · simpa only [Nat.add_sub_cancel] using h
  · intro ξ hξ
    have hzl := algHom_principalSeriesParameter_cocharPoint_eq D C θ c hunr hrank
      (Nat.succ_pos r) m hm πf πp πaway e ω hω emb ξ hξ
    dsimp only at hzl
    rw [hzl]
    congr 1
    rw [map_inv]
    congr 1
    exact (HeckeCharacter.normComp_finiteComponent ω _
      (harrisPlaceOverRestriction (L := L) θ (Φ C.distinguished)) _).symm
  · intro ξ hξ
    exact D.baseChangeEigenvalues_algHom_eq_eigenvalues hRes hUniq hMatch hCST hG₀ T₀ hT₀ hunr
      c P Y τp hτI hτA hτf hτ πp hπI hπA hπf emb ξ hξ _ hw hI hA

end Similitude

end Langlands.Shimura.KottwitzDual
