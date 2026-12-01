import Langlands.Galois.HarrisMiddleDegreeNormalizationStatement
import Langlands.Galois.AlgebraicHeckeCharacterAvatarProof
import Langlands.Galois.CoefficientIdentification
import Langlands.Galois.FinitePlaceResidueCharacteristic
import Langlands.Global.GlobalPlaceTopologyFacts

/-!
# Reduction of the middle-degree normalization to the extension of coefficients

The theorem `harrisMiddleDegreeNormalizationReduction` proves
`HarrisMiddleDegreeNormalizationReductionStatement`: the extension of coefficients of
continuous Galois representations implies the arithmetic normalization
`HarrisMiddleDegreeNormalizationStatement`. Given `W` over `K_λ`, extend its coefficients
along `f : K_λ → ℚ̄_ℓ` and twist the result by the inverse of a `ℚ̄_ℓ^×`-valued adic
avatar `ψ` of the algebraic Hecke character `μ` (from `algebraicHeckeCharacterAvatar` and
`exists_compatibleCoefficientCompletionEmbedding`). At a place `w` where the hypothesis
and the avatar apply, take the uniformizer `π` supplied by the avatar, write
`m = μ_w(π)` and `Q = j(P)`: the roots of `Q` are `q_w^{r/2} m tᵢ`, the constant term `1`
of the Euler polynomial forces `lc(Q)^a = 1`, and the twist by `ψ⁻¹` scales the Euler
variable by `ιℓ(m)⁻¹`, which turns `rev(Q^a)` into `(∏ᵢ (1 - q_w^{r/2} tᵢ X))^a`. The
dimension `a (r + 1)` is the degree of this Euler polynomial at one such place.

This follows Clozel 1991, printed p. 142, where the compatible system of Théorème 5.3 is
the middle-degree cohomology twisted by the abelian character `α_E` of (5.31) (printed
p. 141). With the Library's convention that the avatar of `μ` takes the value `μ_w(ϖ)` at
geometric Frobenius, the character that removes the factor `μ_w(ϖ)` from the Frobenius
eigenvalues is the inverse avatar `ψ⁻¹`.
-/

noncomputable section

universe uV uW uA

namespace Langlands.GaloisRepresentation

open Polynomial Langlands.Global Langlands.Unramified Langlands.Automorphic
open NumberField (IsCMField)
open scoped Valued

namespace MiddleDegreeNormalization

section Polynomials

variable {F : Type*} [Field F]

/-- The reverse of the polynomial `1`. -/
theorem reverse_one : (1 : F[X]).reverse = 1 := by
  simpa using reverse_C (1 : F)

/-- Over a field, reversal is multiplicative on finite products. -/
theorem reverse_multiset_prod (s : Multiset F[X]) : s.prod.reverse = (s.map reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_one
  | cons p s ih =>
    rw [Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Over a field, reversal commutes with powers. -/
theorem reverse_pow (p : F[X]) (a : ℕ) : (p ^ a).reverse = p.reverse ^ a := by
  induction a with
  | zero => simpa using reverse_one
  | succ a ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

/-- The reverse of `X - z` is `1 - z X`. -/
theorem reverse_X_sub_C (z : F) : (X - C z).reverse = 1 - C z * X := by
  have hX : (X : F[X]).reverse = 1 := by
    simpa [reverse_one] using reverse_mul_X (1 : F[X])
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, natDegree_X, pow_one, hX, C_neg, neg_mul,
    ← sub_eq_add_neg]

/-- Reversal commutes with a ring homomorphism from a field to a nontrivial semiring
(such a homomorphism is injective, so it preserves degrees). -/
theorem reverse_map {S : Type*} [Semiring S] [Nontrivial S] (f : F →+* S) (p : F[X]) :
    (p.map f).reverse = p.reverse.map f := by
  rw [Polynomial.reverse, Polynomial.reverse, natDegree_map_eq_of_injective f.injective,
    reflect_map]

end Polynomials

/-- The polynomial identity at a good place: if the roots of `Q ∈ ℂ[X]` are the numbers
`c m t` for `t` in a multiset `T` of units and `lc(Q)^a = 1`, then the reverse of `Q^a`
with its variable scaled by `m⁻¹` is the `a`-th power of `∏_{t ∈ T} (1 - c t X)`. -/
theorem reverse_pow_comp_eq (Q : ℂ[X]) (a : ℕ) (T : Multiset ℂˣ) (c m : ℂ) (hm : m ≠ 0)
    (hroots : Q.roots = T.map fun t : ℂˣ => c * m * (t : ℂ)) (hlc : Q.leadingCoeff ^ a = 1) :
    (Q ^ a).reverse.comp (C m⁻¹ * X) =
      ((T.map fun t : ℂˣ => 1 - C (t : ℂ) * X).prod.comp (C c * X)) ^ a := by
  have hQ : C Q.leadingCoeff * (Q.roots.map fun z => X - C z).prod = Q :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hrev : Q.reverse =
      C Q.leadingCoeff * (T.map fun t : ℂˣ => 1 - C (c * m * (t : ℂ)) * X).prod := by
    conv_lhs => rw [← hQ]
    rw [reverse_mul_of_domain, reverse_C, reverse_multiset_prod, Multiset.map_map, hroots,
      Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun t _ => reverse_X_sub_C (c * m * (t : ℂ))
  rw [reverse_pow, hrev, mul_pow, ← C_pow, hlc, C_1, one_mul, pow_comp, multiset_prod_comp,
    multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, sub_comp, one_comp, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 3
  field_simp

/-- `clozelEulerPolynomial t 1 q` for `n = r + 1` eigenvalues is `∏ (1 - tᵢ X)` with its
variable scaled by `q^{r/2}`. -/
theorem clozelEulerPolynomial_eq {r : ℕ} (t : Eigenvalues (r + 1)) (q : ℕ) :
    clozelEulerPolynomial t 1 q =
      ((t : Multiset ℂˣ).map fun u : ℂˣ => 1 - C (u : ℂ) * X).prod.comp
        (C ((((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)) * X) := by
  have hexp : (((r + 1 : ℕ) : ℝ) - 1) / 2 = (r : ℝ) / 2 := by
    push_cast
    ring
  rw [clozelEulerPolynomial, Eigenvalues.power_one, Eigenvalues.eulerPolynomial, hexp]

/-- The image under a ring homomorphism of `ℂ` into a field of the `a`-th power of
`clozelEulerPolynomial t 1 q`, for `q ≠ 0`, has degree `a (r + 1)`. -/
theorem natDegree_map_clozelEulerPolynomial_pow {r : ℕ} (t : Eigenvalues (r + 1)) {q : ℕ}
    (hq : q ≠ 0) (a : ℕ) {M : Type*} [Field M] (ι : ℂ →+* M) :
    ((clozelEulerPolynomial t 1 q ^ a).map ι).natDegree = a * (r + 1) := by
  have hc : ((((q : ℝ) ^ ((((r + 1 : ℕ) : ℝ) - 1) / 2) : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)) _).ne'
  rw [natDegree_map_eq_of_injective ι.injective, natDegree_pow, clozelEulerPolynomial,
    natDegree_comp, natDegree_C_mul_X _ hc, Eigenvalues.eulerPolynomial_natDegree, mul_one]

/-- The residue cardinality of a finite place is nonzero. -/
theorem residueCardinality_ne_zero {E : Type*} [Field E] [NumberField E] (w : FinitePlace E) :
    residueCardinality w ≠ 0 := by
  rw [residueCardinality, Ne, Ideal.absNorm_eq_zero_iff]
  exact w.ne_bot

section Character

variable {E : Type*} [Field E] {L : Type*} [Field L] [NumberField L] {lam : FinitePlace L}
variable {M : Type*} [Field M]

/-- The inverse of a `λ`-adic character, with values transported along a ring
homomorphism `f` of the coefficient completion. -/
def transportedInverse (f : FiniteCompletion L lam →+* M) (ψ : LambdaAdicCharacter E L lam) :
    Field.absoluteGaloisGroup E →* Mˣ :=
  (Units.map f.toMonoidHom).comp (invMonoidHom.comp ψ.toMonoidHom)

theorem transportedInverse_apply (f : FiniteCompletion L lam →+* M)
    (ψ : LambdaAdicCharacter E L lam) (g : Field.absoluteGaloisGroup E) :
    (transportedInverse f ψ g : M) = (f (ψ g : FiniteCompletion L lam))⁻¹ := by
  simp [transportedInverse]

theorem continuous_transportedInverse [TopologicalSpace M] (f : FiniteCompletion L lam →+* M)
    (hf : Continuous f) (ψ : LambdaAdicCharacter E L lam) :
    Continuous fun g => (transportedInverse f ψ g : M) := by
  change Continuous fun g => f (((ψ g)⁻¹ : (FiniteCompletion L lam)ˣ) : FiniteCompletion L lam)
  exact hf.comp (Units.continuous_coe_inv.comp ψ.continuous)

end Character

section Place

variable {E : Type} [Field E] [NumberField E]

/-- **The Euler polynomial at a good place.** Let `B` be a representation over `ℚ̄_ℓ`
whose Euler polynomial at `w` is the image under `f` of `rev((P^a))` (mapped to `K_λ`),
where the roots of `j(P)` are the numbers `c m t` for `t` in `T`, and let `χ` be a
character unramified at `w` with value `ιℓ(m)⁻¹` at geometric Frobenius. Then the twist of
`B` by `χ` has Euler polynomial `ιℓ((∏ (1 - c t X))^a)` at `w`. -/
theorem hasEulerPolynomialAt_twist {K : Type} [Field K] [NumberField K] (j : K →+* ℂ)
    {ℓ : ℕ} [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ) {lam : FinitePlace K}
    (f : FiniteCompletion K lam →+* PadicAlgCl ℓ)
    (hfj : ∀ x : K, f (NumberField.FinitePlace.embedding lam x) = ιℓ (j x)) (a : ℕ)
    (B : Objects.{0, 0, uV} E (PadicAlgCl ℓ))
    (χ : Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ)
    (hχ : Continuous fun g => (χ g : PadicAlgCl ℓ)) {w : FinitePlace E} {m : ℂ} (hm : m ≠ 0)
    (hI : ∀ i : localInertia w,
      χ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w) i.val) = 1)
    (hF : ∀ g : LocalGroup w, IsGeometricFrobeniusLift w g →
      (χ (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w) g) :
        PadicAlgCl ℓ) = (ιℓ m)⁻¹)
    (T : Multiset ℂˣ) (c : ℂ) (P : K[X])
    (hroots : (P.map j).roots = T.map fun t : ℂˣ => c * m * (t : ℂ))
    (hB : HasEulerPolynomialAt B w
      ((((P ^ a).map (algebraMap K (FiniteCompletion K lam))).reverse).map f)) :
    HasEulerPolynomialAt (twist χ hχ B) w
      ((((T.map fun t : ℂˣ => 1 - C (t : ℂ) * X).prod.comp (C c * X)) ^ a).map
        ιℓ.toRingHom) := by
  obtain ⟨hur, g, hg, hP⟩ := hB
  have hcomp : f.comp (algebraMap K (FiniteCompletion K lam)) = ιℓ.toRingHom.comp j :=
    RingHom.ext hfj
  have hmap : (((P ^ a).map (algebraMap K (FiniteCompletion K lam))).reverse).map f =
      (((P.map j) ^ a).reverse).map ιℓ.toRingHom := by
    rw [← reverse_map, Polynomial.map_map, hcomp, ← Polynomial.map_map, reverse_map,
      Polynomial.map_pow]
  have hlc : (P.map j).leadingCoeff ^ a = 1 := by
    have h0 := eulerPolynomial_coeff_zero (atFinitePlace w B) g
    rw [hP, hmap, coeff_map, coeff_zero_reverse, leadingCoeff_pow] at h0
    apply ιℓ.injective
    rw [map_one]
    exact h0
  refine ⟨isUnramifiedAt_twist χ hχ B hur hI, g, hg, ?_⟩
  calc eulerPolynomial (atFinitePlace w (twist χ hχ B)) g
      = (eulerPolynomial (atFinitePlace w B) g).comp (C (χ
          (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w) g) :
            PadicAlgCl ℓ) * X) := by
        rw [atFinitePlace, eulerPolynomial_pullback, eulerPolynomial_twist]
        rfl
    _ = ((((P.map j) ^ a).reverse).map ιℓ.toRingHom).comp (C (ιℓ m)⁻¹ * X) := by
        rw [hP, hmap, hF g hg]
    _ = ((((P.map j) ^ a).reverse).comp (C m⁻¹ * X)).map ιℓ.toRingHom := by
        rw [Polynomial.map_comp]
        simp [map_inv₀]
    _ = _ := by
        rw [reverse_pow_comp_eq (P.map j) a T c m hm hroots hlc]

end Place

end MiddleDegreeNormalization

open MiddleDegreeNormalization

/-- **The extension of coefficients gives the arithmetic normalization.** -/
theorem harrisMiddleDegreeNormalizationReduction :
    HarrisMiddleDegreeNormalizationReductionStatement.{uV, uW, uA} := by
  intro hCE E _ _ _ _ r c s hs K _ _ j μ hμ ℓ _ ιℓ lam f hf hfj a W ha hW
  obtain ⟨L', hL', hnum, ι', S, av, ψ, hav⟩ := algebraicHeckeCharacterAvatar.{0, 0} E μ hμ
  obtain ⟨lam', f', hlam', hf', hι'⟩ :=
    exists_compatibleCoefficientCompletionEmbedding ℓ ιℓ.symm ι'
  obtain ⟨B, -, hB⟩ := hCE E (FiniteCompletion K lam) (PadicAlgCl ℓ) f hf W
  let χ := transportedInverse f' (ψ lam')
  have hχ : Continuous fun g => (χ g : PadicAlgCl ℓ) :=
    continuous_transportedInverse f' hf' (ψ lam')
  have hgood : ∀ᶠ w : FinitePlace E in Filter.cofinite, ∀ hw : w ∉ s.exceptional,
      HasEulerPolynomialAt (twist χ hχ B) w
        ((clozelEulerPolynomial (s.eigenvalues w hw) 1 (residueCardinality w) ^ a).map
          ιℓ.toRingHom) := by
    have hℓ : ∀ᶠ w : FinitePlace E in Filter.cofinite, residueCharacteristic w ≠ ℓ :=
      (finite_setOf_residueCharacteristic_eq E (Fact.out : ℓ.Prime).ne_zero).eventually_cofinite_notMem
    filter_upwards [hW, S.eventually_cofinite_notMem, hℓ] with w hWw hSw hℓw hw
    obtain ⟨P, hroots, hWP⟩ := hWw hw
    obtain ⟨⟨π, hπ, hμπ⟩, hcoeff⟩ := hav.2 w hSw
    obtain ⟨hψur, hψF⟩ := hcoeff lam' (by rw [hlam']; exact hℓw)
    rw [clozelEulerPolynomial_eq]
    refine hasEulerPolynomialAt_twist j ιℓ f hfj a B χ hχ
      (Units.ne_zero (μ.finiteComponent w π)) ?_ ?_ _ _ P
      (by simpa only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton,
        Multiset.map_map, Function.comp_def] using hroots π hπ) (hB w _ hWP)
    · intro i
      have hi : ψ lam' (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w)
          i.val) = 1 := hψur i
      apply Units.ext
      rw [transportedInverse_apply, hi, Units.val_one, map_one, inv_one, Units.val_one]
    · intro g hg
      have hv : (ψ lam' (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w) g) :
          FiniteCompletion L' lam') = NumberField.FinitePlace.embedding lam' (av w : L') :=
        hψF g hg
      have hfe : f' (NumberField.FinitePlace.embedding lam' (av w : L')) = ιℓ (ι' (av w)) :=
        (RingEquiv.symm_apply_eq ιℓ).mp (hι' _)
      rw [transportedInverse_apply, hv, hfe, hμπ]
  refine ⟨twist χ hχ B, ?_, s, hs, hgood⟩
  have : Infinite (FinitePlace E) := numberField_finitePlaces_infinite E
  obtain ⟨w, hw1, hw2⟩ := (hgood.and s.exceptional.eventually_cofinite_notMem).exists
  obtain ⟨-, g, -, hPg⟩ := hw1 hw2
  have hdeg := eulerPolynomial_natDegree (atFinitePlace w (twist χ hχ B)) g
  rw [hPg, natDegree_map_clozelEulerPolynomial_pow _ (residueCardinality_ne_zero w)] at hdeg
  exact hdeg.symm

end Langlands.GaloisRepresentation
