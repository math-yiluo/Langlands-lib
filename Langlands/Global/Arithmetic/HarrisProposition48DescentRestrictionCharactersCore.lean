import Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction
import Langlands.Global.Arithmetic.HarrisProposition48InducedCoefficientRestriction
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Galois.HeckeCharacterCoefficientInduction
import Langlands.Galois.CyclicRestrictionMultiplicity
import Langlands.Automorphic.Unramified.WeakInductionExistence
import Langlands.Automorphic.DeterminantMultipleSpectrum
import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness
import Langlands.Automorphic.WeakInductionAssociationReduction
import Langlands.Representation.Twist.SubquotientProof

/-!
# Restriction to the characters in the Proposition 4.8 descent, for an algebraic twist

Henniart (2001, §5.10, first part), in the situation of
`Proposition48DescentRestrictionCharactersStatement`, when the twisting character `ψ` is
algebraic (`proposition48DescentRestrictionCharacters_of_isAlgebraic`). Let `R` be the
`ℓ`-adic representation attached to `T₀ = S₀ ⊗ (ψ ∘ det)` with multiplicity `a`, and let
`B = ρ_ψ ⊗ Ind ρ_ξ`, where `ρ_ψ` and `ρ_ξ` realize `ψ` and `ξ · ‖·‖^{b/2}`. Restricted to
`Gal(D̄/D)`, `B` is irreducible, and `R` has the Euler polynomials of `a` copies of `B`. Since
`R` is semisimple, Chebotarev density, Brauer–Nesbitt and Clifford theory for the cyclic
quotient show that every characteristic polynomial of `R` is the product of those of `a` twists
of `B` by powers `ρ_η ^ {i_k}`, `i_k < [D : E]`. Comparing Euler polynomials at
almost every place of `E` gives the conclusion. The statement assumes that `ψ` has finite
order, which implies that it is algebraic; `HarrisProposition48DescentRestrictionCharactersProof`
deduces the statement.
-/

noncomputable section

set_option autoImplicit false

universe uF uV

namespace Langlands

/-- In a group with a normal subgroup `H` of prime index `p`, every element outside `H`
generates the quotient: its `p`-th power lies in `H`, and every element is a power of it
times an element of `H`. -/
theorem Subgroup.exists_pow_mul_of_index_prime {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    {p : ℕ} (hp : p.Prime) (hH : H.index = p) {σ : G} (hσ : σ ∉ H) :
    σ ^ p ∈ H ∧ ∀ g : G, ∃ m : ℕ, ∃ h ∈ H, g = σ ^ m * h := by
  have hcard : Nat.card (G ⧸ H) = p := by rw [← hH, Subgroup.index_eq_card]
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  have hσ1 : (σ : G ⧸ H) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  refine ⟨?_, fun g => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard]
    exact pow_card_eq_one'
  · have hg : (g : G ⧸ H) ∈ Subgroup.zpowers (σ : G ⧸ H) := by
      rw [zpowers_eq_top_of_prime_card hcard hσ1]
      exact Subgroup.mem_top _
    obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.mpr hg : _)
    refine ⟨m, (σ ^ m)⁻¹ * g, ?_, by group⟩
    rw [← QuotientGroup.eq, QuotientGroup.mk_pow]
    exact hm

end Langlands

namespace Langlands.GaloisRepresentation

section TwistPullback

variable {K : Type*} [Field K] {D : Type*} [Field D] [Algebra K D]
  {C : Type*} [Field C] [TopologicalSpace C] [IsTopologicalRing C]

/-- The restriction of a twist is the twist of the restriction. -/
theorem pullbackAlongClosure_twist (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure D)
    (χ : Field.absoluteGaloisGroup K →* Cˣ) (hχ : Continuous fun g => (χ g : C))
    (B : Objects K C) :
    pullbackAlongClosure ι (twist χ hχ B) =
      twist (χ.comp (restrictionAlongClosure ι).toMonoidHom)
        (hχ.comp (restrictionAlongClosure ι).continuous) (pullbackAlongClosure ι B) :=
  rfl

theorem isIrreducible_pullbackAlongClosure_twist
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure D)
    (χ : Field.absoluteGaloisGroup K →* Cˣ) (hχ : Continuous fun g => (χ g : C))
    {B : Objects K C} (hB : (pullbackAlongClosure ι B).val.representation.IsIrreducible) :
    (pullbackAlongClosure ι (twist χ hχ B)).val.representation.IsIrreducible :=
  (isIrreducible_twist_iff (χ.comp (restrictionAlongClosure ι).toMonoidHom)
    (pullbackAlongClosure ι B).val.representation).mpr hB

theorem hasScalarEndomorphisms_pullbackAlongClosure_twist
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure D)
    (χ : Field.absoluteGaloisGroup K →* Cˣ) (hχ : Continuous fun g => (χ g : C))
    {B : Objects K C}
    (hB : FiniteRepresentation.HasScalarEndomorphisms (pullbackAlongClosure ι B).val) :
    FiniteRepresentation.HasScalarEndomorphisms (pullbackAlongClosure ι (twist χ hχ B)).val :=
  fun f => hB (untwistIntertwining (χ.comp (restrictionAlongClosure ι).toMonoidHom) f)

end TwistPullback

end Langlands.GaloisRepresentation

namespace Langlands.Global.Harris

open Polynomial Langlands.GaloisRepresentation Langlands.Unramified

/-- The polynomial identity of the base-field comparison: if the `a`-th power of the Euler
polynomial of `s` with the variable scaled by `κ ≠ 0` is the product over `i` of
`P(c_i X)`, where `P` is `P_ξ` with the variable scaled by `κ`, and `T_i = P_ξ(c_i X)`, then
the `a`-th power of the Euler polynomial of `s` is the product of the `T_i`. -/
theorem eulerPolynomial_pow_eq_prod_of_scaled {n a : ℕ} (s : Eigenvalues n) {κ : ℂ} (hκ : κ ≠ 0)
    (Pξ : ℂ[X]) (c : Fin a → ℂ) (T : Fin a → ℂ[X]) (hT : ∀ i, T i = Pξ.comp (C (c i) * X))
    (h : s.eulerPolynomial.comp (C κ * X) ^ a =
      ∏ i, (Pξ.comp (C κ * X)).comp (C (c i) * X)) :
    s.eulerPolynomial ^ a = ∏ i, T i := by
  apply comp_C_mul_X_injective hκ
  rw [pow_comp, h, prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hT, comp_C_mul_X_comp_C_mul_X, comp_C_mul_X_comp_C_mul_X, mul_comm (c i) κ]

/-- Henniart's scaling factor `q ^ (-(n - 1) / 2)` as a complex unit. -/
def henniartUnit (n q : ℕ) (hq : 0 < q) : ℂˣ :=
  Units.mk0 ((((q : ℝ) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _).ne')

theorem henniartEulerPolynomial_eq_scale {n : ℕ} (α : Eigenvalues n) (q : ℕ) (hq : 0 < q) :
    henniartEulerPolynomial α q = (Eigenvalues.scale (henniartUnit n q hq) α).eulerPolynomial := by
  rw [Eigenvalues.eulerPolynomial_scale]
  rfl

theorem eulerPolynomial_map_eq_multisetEulerPolynomial {n : ℕ} (s : Eigenvalues n) {Λ : Type*}
    [CommRing Λ] (j : ℂ →+* Λ) :
    s.eulerPolynomial.map j =
      multisetEulerPolynomial ((s : Multiset ℂˣ).map fun z : ℂˣ => j (z : ℂ)) := by
  rw [eulerPolynomial_eq_multisetEulerPolynomial, multisetEulerPolynomial_map, Multiset.map_map]
  rfl

/-- The `a`-th power of Henniart's Euler polynomial, mapped to `C`, is the Euler polynomial of
`a` copies of the mapped scaled spectrum. -/
theorem henniartEulerPolynomial_pow_map {n : ℕ} (α : Eigenvalues n) (q : ℕ) (hq : 0 < q) (a : ℕ)
    {Λ : Type*} [CommRing Λ] (j : ℂ →+* Λ) :
    (henniartEulerPolynomial α q ^ a).map j = multisetEulerPolynomial
      (a • ((Eigenvalues.scale (henniartUnit n q hq) α : Multiset ℂˣ).map
        fun z : ℂˣ => j (z : ℂ))) := by
  rw [Polynomial.map_pow, henniartEulerPolynomial_eq_scale α q hq,
    eulerPolynomial_map_eq_multisetEulerPolynomial, multisetEulerPolynomial_nsmul]

theorem radius_eq_henniartUnit {n b : ℕ} (q : ℕ) (hq : 0 < q) (hb : b + 1 = n) :
    ((Cohomology.Weights.radius q (-(b : ℤ)) : ℝ) : ℂ) = (henniartUnit n q hq : ℂ) := by
  change ((Cohomology.Weights.radius q (-(b : ℤ)) : ℝ) : ℂ) =
    (((q : ℝ) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ)
  congr 1
  rw [Cohomology.Weights.radius]
  congr 1
  subst hb
  push_cast
  ring

/-- The polynomial identity of the base-field comparison, with the coefficient map. -/
theorem eulerPolynomial_pow_eq_prod_of_henniart {n a : ℕ} (sv : Eigenvalues n) (q : ℕ)
    (hq : 0 < q) (b : ℕ) (hb : b + 1 = n) {Λ : Type*} [Field Λ] (ιℓ : ℂ →+* Λ) (Pξ : ℂ[X])
    (ψv ηv : ℂ) (j : Fin a → ℕ) (T : Fin a → ℂ[X])
    (hT : ∀ i, T i = Pξ.comp (C (ψv * ηv ^ j i) * X))
    (h : (henniartEulerPolynomial sv q ^ a).map ιℓ = ∏ i,
      (((Pξ.comp (C ((Cohomology.Weights.radius q (-(b : ℤ)) : ℝ) : ℂ) * X)).map ιℓ).comp
        (C (ιℓ ψv) * X)).comp (C (ιℓ ηv ^ j i) * X)) :
    sv.eulerPolynomial ^ a = ∏ i, T i := by
  have hmap : ∀ (P : ℂ[X]) (c : ℂ), (P.map ιℓ).comp (C (ιℓ c) * X) = (P.comp (C c * X)).map ιℓ :=
    fun P c => by rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have h2 : (henniartEulerPolynomial sv q ^ a).map ιℓ = (∏ i,
      ((Pξ.comp (C ((Cohomology.Weights.radius q (-(b : ℤ)) : ℝ) : ℂ) * X)).comp
        (C ψv * X)).comp (C (ηv ^ j i) * X)).map ιℓ := by
    rw [h, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hmap, ← map_pow, hmap]
  have h' := Polynomial.map_injective ιℓ ιℓ.injective h2
  rw [radius_eq_henniartUnit q hq hb] at h'
  have hlhs : henniartEulerPolynomial sv q =
      sv.eulerPolynomial.comp (C (henniartUnit n q hq : ℂ) * X) := rfl
  rw [hlhs] at h'
  refine eulerPolynomial_pow_eq_prod_of_scaled sv (henniartUnit n q hq).ne_zero Pξ
    (fun i => ψv * ηv ^ j i) T hT ?_
  rw [h']
  exact Finset.prod_congr rfl fun i _ => comp_C_mul_X_comp_C_mul_X _ _ _

/-- The polynomial identity of the comparison over `D` at a place `w` of residue degree `f`. -/
theorem eulerPolynomial_power_scale_eq {n : ℕ} (sv s₀v tw : Eigenvalues n) (ψu κ : ℂˣ) (f : ℕ)
    (PM Palg : ℂ[X]) (ρ cψ : ℂ) (hsv : sv = Eigenvalues.scale ψu s₀v)
    (htw : tw = Eigenvalues.power s₀v f) (hPM : tw.eulerPolynomial = PM)
    (hPalg : Palg = PM.comp (C ρ * X)) (hval : (κ : ℂ) ^ f * (ψu : ℂ) ^ f = ρ * cψ) :
    (Eigenvalues.power (Eigenvalues.scale κ sv) f).eulerPolynomial = Palg.comp (C cψ * X) := by
  rw [Eigenvalues.power_scale, hsv, Eigenvalues.power_scale, ← htw, Eigenvalues.scale_scale,
    Eigenvalues.eulerPolynomial_scale, hPM, hPalg, comp_C_mul_X_comp_C_mul_X]
  congr 3

theorem radius_pow (q f : ℕ) (w : ℤ) :
    Cohomology.Weights.radius (q ^ f) w = Cohomology.Weights.radius q w ^ f := by
  rw [Cohomology.Weights.radius, Cohomology.Weights.radius, Nat.cast_pow,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q),
    ← Real.rpow_mul (Nat.cast_nonneg q), mul_comm]

theorem heckeCharacter_pow_apply {K : Type*} [Field K] [NumberField K] (η : HeckeCharacter K)
    (j : ℕ) (y : IdeleClasses K) : (η ^ j) y = η y ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, ContinuousMonoidHom.mul_apply, ih, pow_succ]

theorem finiteComponent_mul_pow {K : Type*} [Field K] [NumberField K] (ψ η : HeckeCharacter K)
    (j : ℕ) (v : FinitePlace K) (x : (FiniteCompletion K v)ˣ) :
    (ψ * η ^ j).finiteComponent v x = ψ.finiteComponent v x * η.finiteComponent v x ^ j := by
  change (ψ * η ^ j) (finiteClassInclusion K v x) =
    ψ (finiteClassInclusion K v x) * η (finiteClassInclusion K v x) ^ j
  rw [ContinuousMonoidHom.mul_apply, heckeCharacter_pow_apply]

theorem isUnramifiedAt_mul_pow {K : Type*} [Field K] [NumberField K] {ψ η : HeckeCharacter K}
    {v : FinitePlace K} (hψ : ψ.IsUnramifiedAt v) (hη : η.IsUnramifiedAt v) (j : ℕ) :
    (ψ * η ^ j).IsUnramifiedAt v := fun x hx => by
  rw [finiteComponent_mul_pow, hψ x hx, hη x hx, one_pow, one_mul]

section Core

attribute [local instance 1100] DivisionSemiring.to_moduleIsTorsionFree

open NumberField Langlands.Automorphic Langlands.Automorphic.Unramified
open AdelicFunctoriality Langlands.Automorphic.Unramified.WeakInduction

/-- **Restriction to the characters, for an algebraic twist** (Henniart 2001, §5.10, first
part). In the situation of `Proposition48DescentRestrictionCharactersStatement`, if the
twisting character `ψ` is algebraic, then for some `a > 0` and exponents `i_k < [D : E]`, the
`a`-th power of the Euler polynomial of `T₀` is at almost every place the product of the Euler
polynomials weakly induced from `ξ · ((ψ η^{i_k}) ∘ N_{E'/E})`. -/
theorem proposition48DescentRestrictionCharacters_of_isAlgebraic
    (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L)
    [CompactSpace (AdeleQuotient D)]
    (hvalid : Q.IsAuxiliaryValid) (hprime : Q.IsPrimeCyclicStep D)
    (hsingle : Nat.card (Q.MackeyIndex D) = 1)
    (r : ℕ) (S : CuspidalOperatorRealization D r)
    (hmack : Q.IsMackeyConstituent.{uF, uV} D 1 S.isoClass)
    (η : HeckeCharacter Q.E) (hη : η.HasNormKernel D)
    (S₀ T₀ : CuspidalOperatorRealization Q.E r) (ψ : HeckeCharacter Q.E)
    (hbc : CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{0, 0, uV, uV}
      S.isoClass S₀.isoClass)
    (hdet : OperatorRealization.IsDeterminantMultiple ψ S₀.realization T₀.realization)
    (hψ : IsAlgebraic ψ)
    (hR : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ),
      ∃ (a : ℕ) (R : Objects.{0, 0, uV} Q.E (PadicAlgCl ℓ)),
        0 < a ∧ R.val.rank = a * (r + 1) ∧
        Representation.IsSemisimpleRepresentation R.val.representation ∧
        T₀.isoClass.IsHenniartAssociatedAt.{0, 0, uV, uV} ιℓ.toRingHom R a) :
    ∃ (a : ℕ) (i : Fin a → ℕ) (s : SpectralSystem (FinitePlace Q.E) (r + 1))
      (t : Fin a → SpectralSystem (FinitePlace Q.E) (r + 1)),
      0 < a ∧ (∀ k, i k < Module.finrank Q.E D) ∧
      CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, uV} T₀.isoClass s ∧
      (∀ k, (t k).IsWeakInductionOf
        (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i k))) ∧
      ∀ᶠ v in Filter.cofinite, ∀ (hs : v ∉ s.exceptional)
        (ht : ∀ k, v ∉ (t k).exceptional),
        s.eulerPolynomial v hs ^ a = ∏ k, (t k).eulerPolynomial v (ht k) := by
  classical
  obtain ⟨-, -, -, hclosure, -, -, -, -, -, halg, hreg, hconj, -⟩ := hvalid
  have : Normal Q.E Q.L := by
    have := hclosure
    exact IsNormalClosure.normal (K := Q.E')
  have : IsGalois Q.E D := hprime.1
  have : IsCyclic (D ≃ₐ[Q.E] D) := hprime.2.1
  have : Normal Q.E D := hprime.1.to_normal
  have hp : (Module.finrank Q.E D).Prime := hprime.2.2
  set b := Module.finrank Q.E Q.E' - 1 with hbdef
  have hξalgA : IsAlgebraic (Q.ξ * HeckeCharacter.normPower Q.E' ((b : ℂ) / 2)) :=
    isAlgebraic_mul_normPower b Q.ξ halg
  -- the compositum `M = D · E'` and the closure embeddings
  let M := Q.mackeyField D 1
  let : Algebra Q.E' M := (Q.mackeyEmbedding D).toAlgebra
  let : Algebra D M := (IntermediateField.inclusion (show D ≤ M from le_sup_left)).toAlgebra
  have hDM : ∀ d : D, ((algebraMap D M d : M) : Q.L) = d := fun _ => rfl
  have hE'M : ∀ a : Q.E', ((algebraMap Q.E' M a : M) : Q.L) = algebraMap Q.E' Q.L a :=
    Q.mackeyEmbedding_coe D
  let e : AlgebraicClosure Q.E →ₐ[Q.E] AlgebraicClosure Q.E' := IsAlgClosed.lift
  let eD : AlgebraicClosure Q.E →ₐ[Q.E] AlgebraicClosure D := IsAlgClosed.lift
  let eM : AlgebraicClosure D →ₐ[D] AlgebraicClosure M := IsAlgClosed.lift
  let ej : AlgebraicClosure Q.E' →ₐ[Q.E'] AlgebraicClosure M := IsAlgClosed.lift
  -- the coefficients and the representation `R`
  let ιℓ : ℂ ≃+* PadicAlgCl 2 := (padicAlgClComplexEquiv 2).symm
  obtain ⟨a, R, ha, hrank, hss, s, hs, hRs⟩ := hR 2 ιℓ
  -- realizations of `ξ ‖·‖^{b/2}`, `ψ` and `η`
  obtain ⟨Lf, fieldL, numberFieldL, ι, ψξ, hψξ⟩ :=
    algebraicHeckeLambdaAdicRealization.{0, 0} Q.E' _ hξalgA
  let := fieldL
  let := numberFieldL
  obtain ⟨lam, f, -, hf, hfι⟩ := exists_compatibleCoefficientCompletionEmbedding 2 ιℓ.symm ι
  have hfj : ∀ x : Lf, f (NumberField.FinitePlace.embedding lam x) = ιℓ.toRingHom (ι x) := by
    intro x
    rw [← hfι x]
    exact (ιℓ.apply_symm_apply _).symm
  have hρξ : IsCoefficientRealization ιℓ.toRingHom
      (Q.ξ * HeckeCharacter.normPower Q.E' ((b : ℂ) / 2)) (mapCoefficients f hf (ψξ lam)) :=
    IsCoefficientRealization.of_lambdaAdic _ ι hψξ lam f hf hfj
  have hρξM : IsCoefficientRealization ιℓ.toRingHom
      (HeckeCharacter.normComp (L := M) (Q.ξ * HeckeCharacter.normPower Q.E' ((b : ℂ) / 2)))
      ((mapCoefficients f hf (ψξ lam)).comp (restrictionAlongClosure ej)) :=
    IsCoefficientRealization.of_lambdaAdic_normComp _ ι hψξ lam f hf hfj ej
  obtain ⟨ρψ, hρψ, hρψN⟩ := exists_coefficientRealization ψ hψ 2 ιℓ
  have hηA : IsAlgebraic η := isAlgebraic_of_hasFiniteOrder hη.hasFiniteOrder
  obtain ⟨ρη, hρη, hρηN⟩ := exists_coefficientRealization η hηA 2 ιℓ
  -- the representation `B = ρ_ψ ⊗ Ind ρ_ξ`
  let B₀ := HeckeInduction.inducedObject e (mapCoefficients f hf (ψξ lam))
  have hψc : Continuous fun g => ((ρψ.toMonoidHom g : (PadicAlgCl 2)ˣ) : PadicAlgCl 2) :=
    Units.continuous_val.comp ρψ.continuous
  let B := GaloisRepresentation.twist ρψ.toMonoidHom hψc B₀
  obtain ⟨hirr, hscal, ⟨eqv⟩⟩ := Q.pullbackAlongClosure_inducedObject_spec D hDM hE'M hsingle
    hreg hconj b ι ψξ hψξ e eD eM ej lam f hf
  -- the rank `r + 1 = [E' : E]`
  have hrankM : r + 1 = Module.finrank D M :=
    CuspidalOperatorRealization.IsoClass.IsWeakAutomorphicInductionOf.rank_eq hmack
  have hMD : Module.finrank D M = Module.finrank Q.E Q.E' := by
    have h1 := HeckeInduction.inducedObject_rank e (mapCoefficients f hf (ψξ lam))
    have h2 := HeckeInduction.inducedObject_rank eM
      ((mapCoefficients f hf (ψξ lam)).comp (restrictionAlongClosure ej))
    have h3 := eqv.toLinearEquiv.finrank_eq
    exact h2.symm.trans (h3.symm.trans h1)
  have hrk : r + 1 = Module.finrank Q.E Q.E' := hrankM.trans hMD
  have hbr : b + 1 = r + 1 := by omega
  -- the generator `σ` of `Gal(Ē/E)` modulo the image of `Gal(D̄/D)`
  let H := (restrictionAlongClosure eD).toMonoidHom.range
  have hHn : H.Normal := range_restrictionAlongClosure_normal eD
  have hHi : H.index = Module.finrank Q.E D := index_range_restrictionAlongClosure eD
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ H := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have htop : H = ⊤ := eq_top_iff.mpr fun g _ => hall g
    rw [htop, Subgroup.index_top] at hHi
    exact hp.one_lt.ne hHi
  obtain ⟨hσp, hcover⟩ := Langlands.Subgroup.exists_pow_mul_of_index_prime H hp hHi hσ
  -- `ρ_η` is trivial on `Gal(D̄/D)` and primitive of order `p` at `σ`
  have hηN : HeckeCharacter.normComp (L := D) η = 1 := by
    apply ContinuousMonoidHom.ext
    intro x
    exact hη.isTrivialOnNorm x
  have hρηD : ρη.comp (restrictionAlongClosure eD) = 1 := by
    apply IsCoefficientRealization.eq_one (j := ιℓ.toRingHom)
    rw [← hηN]
    exact hρηN D eD
  have hχH : ∀ h ∈ H, ρη.toMonoidHom h = 1 := by
    rintro _ ⟨y, rfl⟩
    exact DFunLike.congr_fun hρηD y
  have hηord : orderOf η = Module.finrank Q.E D :=
    ((HeckeCharacter.cyclicNormKernelCharacter.{0, 0} Q.E D).2 η hη).1
  have hρησ1 : ρη σ ≠ 1 := by
    intro h1
    have hall : ρη = 1 := by
      apply ContinuousMonoidHom.ext
      intro g
      obtain ⟨m, h, hh, rfl⟩ := hcover g
      have hh1 : ρη h = 1 := hχH h hh
      rw [map_mul, map_pow, h1, one_pow, one_mul, hh1, ContinuousMonoidHom.coe_one, Pi.one_apply]
    have hη1 : η = 1 :=
      IsCoefficientRealization.heckeCharacter_eq_one ιℓ.injective (hall ▸ hρη)
    rw [hη1, orderOf_one] at hηord
    exact hp.one_lt.ne hηord
  have hχσ : IsPrimitiveRoot ((ρη.toMonoidHom σ : (PadicAlgCl 2)ˣ) : PadicAlgCl 2)
      (Module.finrank Q.E D) := by
    have : Fact (Module.finrank Q.E D).Prime := ⟨hp⟩
    have hpow : (ρη σ) ^ Module.finrank Q.E D = 1 := by
      rw [← map_pow]
      exact hχH _ hσp
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
    exact orderOf_eq_prime hpow hρησ1
  -- spectral data of `S`, `S₀` and `T₀`
  obtain ⟨tM, htM, htMind⟩ := hmack
  obtain ⟨s₀, tS, hs₀, htS, hbcS⟩ := hbc
  obtain ⟨P', rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff T₀ s).mp hs
  obtain ⟨P₀, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S₀ s₀).mp hs₀
  have hϖc : ∀ v : FinitePlace Q.E,
      Valued.v (((CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit :
        (FiniteCompletion Q.E v)ˣ) : FiniteCompletion Q.E v) = WithZero.exp (-1 : ℤ) :=
    fun v => CompletionPadic.valued_uniformizerUnit_padicFieldAt v rfl
  have hq : ∀ v : FinitePlace Q.E, 0 < residueCardinality v := fun v =>
    Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa using v.ne_bot)⟩)
  have hψun : ∀ᶠ v : FinitePlace Q.E in Filter.cofinite, ψ.IsUnramifiedAt v :=
    hρψ.mono fun v hv => hv.1
  have hvE : ∀ᶠ v : FinitePlace Q.E in Filter.cofinite,
      v ∉ P'.spectralSystem.exceptional ∧ v ∉ P₀.spectralSystem.exceptional ∧
      ψ.IsUnramifiedAt v ∧
      (∀ hv : v ∉ P'.spectralSystem.exceptional, HasEulerPolynomialAt R v
        ((henniartEulerPolynomial (P'.spectralSystem.eigenvalues v hv)
          (residueCardinality v) ^ a).map ιℓ.toRingHom)) ∧
      ∃ (hs₀ : v ∉ P₀.spectralSystem.exceptional)
        (ht : ∀ w : FinitePlacesAbove D v, w.1 ∉ tS.exceptional),
        (∀ w : FinitePlacesAbove D v, w.1.asIdeal.ramificationIdx (𝓞 Q.E) = 1) ∧
        ∀ w : FinitePlacesAbove D v, tS.eigenvalues w.1 (ht w) =
          (P₀.spectralSystem.eigenvalues v hs₀).power (w.1.asIdeal.inertiaDeg (𝓞 Q.E)) := by
    filter_upwards [P'.spectralSystem.exceptional.eventually_cofinite_notMem,
      P₀.spectralSystem.exceptional.eventually_cofinite_notMem, hψun, hRs, hbcS]
      with v h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hχM : HeckeCharacter.normComp (L := M)
      (Q.ξ * HeckeCharacter.normPower Q.E' ((b : ℂ) / 2)) =
      Q.mackeyCharacter D 1 * HeckeCharacter.normPower M ((b : ℂ) / 2) := by
    rw [← Q.mackeyCharacter_one_eq_normComp D,
      ← Langlands.LocalFactor.NonabelianBrauer.normComp_normPower (k := Q.E') (M := M)
        ((b : ℂ) / 2)]
    rfl
  -- the comparison over `D`
  have hE : ∀ᶠ w : FinitePlace D in Filter.cofinite, ∃ Qw : (PadicAlgCl 2)[X],
      HasEulerPolynomialAt (pullbackAlongClosure eD R) w (Qw ^ a) ∧
        HasEulerPolynomialAt (pullbackAlongClosure eD B) w Qw := by
    filter_upwards [(AdelicFunctoriality.tendsto_under_cofinite (K := Q.E) (L := D)).eventually hvE,
      tM.exceptional.eventually_cofinite_notMem, htMind.2,
      IsCoefficientRealization.eventually_hasEulerPolynomialAt_inducedObject eM hρξM,
      hρψN D eD] with w hv hwM htMw hE1 hψw
    obtain ⟨hvs, hv₀, hψv, hRv, hs₀, htw, hramw, hbcw⟩ := hv
    set v := w.under (𝓞 Q.E) with hvdef
    let w' : FinitePlacesAbove D v := ⟨w, liesOver_under w⟩
    set fw := w.asIdeal.inertiaDeg (𝓞 Q.E) with hfw
    set κu := henniartUnit (r + 1) (residueCardinality v) (hq v) with hκu
    set sv := P'.spectralSystem.eigenvalues v hvs with hsvdef
    set mR : Multiset (PadicAlgCl 2) := (Eigenvalues.scale κu sv : Multiset ℂˣ).map
      fun z : ℂˣ => ιℓ.toRingHom (z : ℂ) with hmR
    refine ⟨multisetEulerPolynomial (mR.map fun z => z ^ fw), ?_, ?_⟩
    · have h1 := hRv hvs
      rw [henniartEulerPolynomial_pow_map sv _ (hq v) a ιℓ.toRingHom] at h1
      have hcard : Multiset.card (a • mR) = R.val.rank := by
        rw [Multiset.card_nsmul, Multiset.card_map, hrank]
        simp
      have h2 := HasEulerPolynomialAt.pullbackAlongClosure_multisetEulerPolynomial eD w hcard h1
      rwa [Multiset.map_nsmul, multisetEulerPolynomial_nsmul] at h2
    · obtain ⟨ϖM, hϖM⟩ := exists_isUniformizerFamily (E := D) (E' := M) w
      obtain ⟨ϖw, hϖw⟩ := exists_uniformizer w
      obtain ⟨-, hEM⟩ := hE1
      have hB0w := (QuadraticFrobeniusPatching.hasEulerPolynomialAt_equiv eqv w _).mpr
        (hEM ϖM hϖM)
      obtain ⟨-, hψwI, hψwF⟩ := hψw
      have hBw := hB0w.twist_of_frobenius
        (ρψ.toMonoidHom.comp (restrictionAlongClosure eD).toMonoidHom)
        (hψc.comp (restrictionAlongClosure eD).continuous) hψwI
        (fun g hg => hψwF ϖw hϖw g hg)
      have hBw' : HasEulerPolynomialAt (pullbackAlongClosure eD B) w _ := hBw
      have hsv : sv = Eigenvalues.scale (ψ.finiteUniformizerValue v)
          (P₀.spectralSystem.eigenvalues v hv₀) :=
        CuspidalOperatorRealization.eigenvalues_eq_scale_of_isDeterminantMultiple S₀ T₀ P₀ P'
          hdet v hψv hv₀ hvs
      have htwe : tS.eigenvalues w (htw w') =
          (P₀.spectralSystem.eigenvalues v hv₀).power fw := hbcw w'
      have hPM : (tS.eigenvalues w (htw w')).eulerPolynomial =
          inducedEulerPolynomial (Q.mackeyCharacter D 1) w ϖM := by
        rw [CuspidalOperatorRealization.IsoClass.HasSpectralSystem.eigenvalues_eq htS htM w
          (htw w') hwM]
        exact (htMw hwM).2 ϖM hϖM
      have hPalg : inducedEulerPolynomial (HeckeCharacter.normComp (L := M)
          (Q.ξ * HeckeCharacter.normPower Q.E' ((b : ℂ) / 2))) w ϖM =
          (inducedEulerPolynomial (Q.mackeyCharacter D 1) w ϖM).comp
            (C ((Cohomology.Weights.radius (residueCardinality w) (-(b : ℤ)) : ℝ) : ℂ) * X) := by
        rw [hχM]
        exact inducedEulerPolynomial_mul_normPower _ b w ϖM hϖM
      have hcψ : ((HeckeCharacter.normComp (L := D) ψ).finiteComponent w ϖw : ℂ) =
          (ψ.finiteUniformizerValue v : ℂ) ^ fw := by
        rw [HeckeCharacter.normComp_finiteComponent_uniformizer ψ v w' (hramw w') hψv ϖw hϖw _
          (hϖc v)]
        rfl
      have hqw : residueCardinality w = residueCardinality v ^ fw := by
        let := w.isPrime
        exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
      have hval : (κu : ℂ) ^ fw * (ψ.finiteUniformizerValue v : ℂ) ^ fw =
          ((Cohomology.Weights.radius (residueCardinality w) (-(b : ℤ)) : ℝ) : ℂ) *
            ((HeckeCharacter.normComp (L := D) ψ).finiteComponent w ϖw : ℂ) := by
        rw [hcψ, hqw, radius_pow, Complex.ofReal_pow, radius_eq_henniartUnit _ (hq v) hbr]
      have key := eulerPolynomial_power_scale_eq sv (P₀.spectralSystem.eigenvalues v hv₀)
        (tS.eigenvalues w (htw w')) (ψ.finiteUniformizerValue v) κu fw _ _ _ _ hsv htwe hPM
        hPalg hval
      have hL : multisetEulerPolynomial (mR.map fun z => z ^ fw) =
          (Eigenvalues.power (Eigenvalues.scale κu sv) fw).eulerPolynomial.map ιℓ.toRingHom := by
        rw [eulerPolynomial_map_eq_multisetEulerPolynomial]
        congr 1
        rw [hmR, Multiset.map_map, Eigenvalues.power, Sym.coe_map, Multiset.map_map]
        refine Multiset.map_congr rfl fun z _ => ?_
        simp
      have hQw : multisetEulerPolynomial (mR.map fun z => z ^ fw) =
          (Polynomial.map ιℓ.toRingHom (inducedEulerPolynomial (HeckeCharacter.normComp (L := M)
            (Q.ξ * HeckeCharacter.normPower Q.E' ((b : ℂ) / 2))) w ϖM)).comp
            (C (ιℓ.toRingHom ((HeckeCharacter.normComp (L := D) ψ).finiteComponent w ϖw : ℂ)) *
              X) := by
        rw [hL, key, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      rw [hQw]
      exact hBw'
  -- Brauer–Nesbitt over `D` and Clifford theory (`R` semisimple): the characteristic
  -- polynomials of `R` are those of a sum of twists of `B` by powers of `ρ_η`
  obtain ⟨j, hjp, hchar⟩ := CyclicRestriction.exists_charpoly_twist_of_eulerPolynomial_pow eD R B
    hss (isIrreducible_pullbackAlongClosure_twist eD _ hψc hirr)
    (hasScalarEndomorphisms_pullbackAlongClosure_twist eD _ hψc hscal) a hE σ hp.ne_zero hσp
    hcover ρη.toMonoidHom hχH hχσ
  choose t ht using fun k : Fin a => SpectralSystem.exists_isWeakInductionOf (E := Q.E)
    (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ j k)) hrk
  refine ⟨a, j, P'.spectralSystem, t, ha, hjp, hs, ht, ?_⟩
  -- the comparison over `E`
  filter_upwards [hRs, IsCoefficientRealization.eventually_hasEulerPolynomialAt_inducedObject e hρξ,
    hρψ, hρη, Filter.eventually_all.mpr fun k => (ht k).2] with v hRv hBv hψv hηv htv
  intro hvs htk
  obtain ⟨hunrv, hB0⟩ := hBv
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizerFamily (E := Q.E) (E' := Q.E') v
  obtain ⟨hψU, hψI, hψF⟩ := hψv
  obtain ⟨hηU, hηI, hηF⟩ := hηv
  have hBv' := (hB0 ϖ hϖ).twist_of_frobenius ρψ.toMonoidHom hψc hψI
    (fun g hg => hψF _ (hϖc v) g hg)
  have hRv' := CyclicRestriction.hasEulerPolynomialAt_of_charpoly_twist j ρη.toMonoidHom hchar
    (hRv hvs).1 hBv' (fun g hg => hηF _ (hϖc v) g hg)
  have huniq := (hRv hvs).unique hRv'
  rw [inducedEulerPolynomial_mul_normPower Q.ξ b v ϖ hϖ] at huniq
  refine eulerPolynomial_pow_eq_prod_of_henniart _ _ (hq v) b hbr ιℓ.toRingHom _ _ _ j
    (fun k => (t k).eulerPolynomial v (htk k)) (fun k => ?_) huniq
  obtain ⟨-, heq⟩ := htv k (htk k)
  rw [heq ϖ hϖ, inducedEulerPolynomial_mul_normComp Q.ξ (ψ * η ^ j k) v (fun w => (hunrv w).1)
    (isUnramifiedAt_mul_pow hψU hηU (j k)) ϖ hϖ _ (hϖc v), finiteComponent_mul_pow]
  push_cast
  rfl

end Core

end Langlands.Global.Harris
