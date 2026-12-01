import Langlands.Global.Factors.SpectralPairLogLimitStatement
import Langlands.Representation.Unramified.EigenvalueScaling
import Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Automorphic.Unramified.WeakBaseChangeCentralCharacter
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityReduction

/-!
# The equality of the twisting exponents from limits of pair logarithmic series

Henniart (2001), §5.10: in the descent step of Harris's Proposition 4.8 with multiplicity,
if the `a`-th power of the Euler polynomial of `T₀ = S₀ ⊗ (ψ ∘ det)` is at almost every place
the product of the Euler polynomials weakly induced from `ξ · ((ψ η^{i_k}) ∘ N)`, then all
exponents `i_k` agree. The proof here derives this from the three proposition definitions of
`Langlands.Global.Factors.SpectralPairLogLimitStatement`.
-/

noncomputable section

set_option autoImplicit false

open Filter Topology Polynomial

universe uF uV

namespace Langlands.Global.Harris

open NumberField Langlands.Unramified Langlands.Global.SpectralPairLog
open Langlands.Automorphic.Unramified.WeakInduction Langlands.Global.AdelicFunctoriality
open scoped NumberField

namespace DescentPairPole

/-! ### Unordered spectra -/

/-- A sum over the concatenation of a finite family of spectra is the sum of the sums. -/
theorem sum_map_finiteSum {J : Type*} [Fintype J] {n : J → ℕ} (s : ∀ j, Eigenvalues (n j))
    (g : ℂˣ → ℂ) :
    (((Eigenvalues.finiteSum s : Eigenvalues (∑ j, n j)) : Multiset ℂˣ).map g).sum =
      ∑ j, ((s j : Multiset ℂˣ).map g).sum := by
  classical
  change ((∑ j, (s j : Multiset ℂˣ)).map g).sum = _
  have h (t : Finset J) :
      ((∑ j ∈ t, (s j : Multiset ℂˣ)).map g).sum = ∑ j ∈ t, ((s j : Multiset ℂˣ).map g).sum := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih => simp [Finset.sum_insert hj, Multiset.map_add, Multiset.sum_add, ih]
  exact h Finset.univ

/-- If the `a`-th power of the Euler polynomial of `A` is the product of those of the `B k`,
then `a` times any additive function of `A` is the sum of its values on the `B k`. -/
theorem mul_sum_map_of_eulerPolynomial_pow {n a : ℕ} (A : Eigenvalues n)
    (B : Fin a → Eigenvalues n)
    (hE : A.eulerPolynomial ^ a = ∏ k, (B k).eulerPolynomial) (g : ℂˣ → ℂ) :
    (a : ℂ) * ((A : Multiset ℂˣ).map g).sum = ∑ k, ((B k : Multiset ℂˣ).map g).sum := by
  have hX : (Eigenvalues.finiteSum (fun _ : Fin a => A)).eulerPolynomial =
      (Eigenvalues.finiteSum B).eulerPolynomial := by
    rw [Eigenvalues.eulerPolynomial_finiteSum, Eigenvalues.eulerPolynomial_finiteSum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hE]
  have hc := Automorphic.Unramified.CuspidalSpectralRigidityReduction.coe_eq_of_eulerPolynomial_eq
    _ _ hX
  have h := congrArg (fun m : Multiset ℂˣ => (m.map g).sum) hc
  rw [sum_map_finiteSum, sum_map_finiteSum] at h
  rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- If the Euler polynomial of `y` is that of `x` at `c X`, then every additive function of `y`
is the corresponding function of `x` after scaling by `c`. -/
theorem sum_map_of_eulerPolynomial_comp {n : ℕ} (x y : Eigenvalues n) (c : ℂˣ)
    (h : y.eulerPolynomial = x.eulerPolynomial.comp (C (c : ℂ) * X)) (g : ℂˣ → ℂ) :
    ((y : Multiset ℂˣ).map g).sum = ((x : Multiset ℂˣ).map fun z : ℂˣ => g (c * z)).sum := by
  have hc := Automorphic.Unramified.CuspidalSpectralRigidityReduction.coe_eq_of_eulerPolynomial_eq
    y (x.map fun z => c * z) (h.trans (Eigenvalues.eulerPolynomial_scale c x).symm)
  rw [hc, Sym.coe_map, Multiset.map_map]
  rfl

/-- The power trace of a spectrum as a sum over its multiset. -/
theorem powerTrace_eq_sum_map {n : ℕ} (x : Eigenvalues n) (k : ℕ) :
    x.powerTrace k = ((x : Multiset ℂˣ).map fun z : ℂˣ => (z : ℂ) ^ k).sum := rfl

/-- The power trace of the inverse spectrum as a sum over the original multiset. -/
theorem powerTrace_inv_eq_sum_map {n : ℕ} (x : Eigenvalues n) (k : ℕ) :
    Eigenvalues.powerTrace (x.map fun z => z⁻¹) k =
      ((x : Multiset ℂˣ).map fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ) ^ k).sum := by
  rw [Eigenvalues.powerTrace, Sym.coe_map, Multiset.map_map]
  rfl

/-! ### Powers of a root of unity -/

/-- Exponents congruent modulo `p` give the same power of an element of order dividing `p`. -/
theorem pow_eq_pow_of_natCast_eq {G : Type*} [Monoid G] {ζ : G} {p : ℕ} (hζ : ζ ^ p = 1)
    {m n : ℕ} (h : (m : ZMod p) = n) : ζ ^ m = ζ ^ n := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.mod_add_div m p, ← Nat.mod_add_div n p, pow_add, pow_add, pow_mul, pow_mul, hζ,
    one_pow, one_pow, h]

/-- A rotation of `{0, …, p - 1}` does not change a sum over it. -/
theorem sum_range_mod_add {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p) (d : ℕ)
    (f : ℕ → M) : ∑ e ∈ Finset.range p, f ((e + d) % p) = ∑ e ∈ Finset.range p, f e := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [Finset.sum_range (fun e => f ((e + d) % p)), Finset.sum_range f]
  let d' : Fin p := ⟨d % p, Nat.mod_lt _ hp⟩
  have h : ∀ e : Fin p, (e + d') = ⟨((e : ℕ) + d) % p, Nat.mod_lt _ hp⟩ := by
    intro e
    apply Fin.ext
    rw [Fin.val_add]
    simp [d', Nat.add_mod_mod]
  calc ∑ e : Fin p, f (((e : ℕ) + d) % p) = ∑ e : Fin p, f ((e + d' : Fin p) : ℕ) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [h e]
    _ = ∑ e : Fin p, f (e : ℕ) := Equiv.sum_comp (Equiv.addRight d') (fun e : Fin p => f e)

/-! ### Hecke characters -/

/-- The uniformizer value of `χ^n` is the `n`-th power of that of `χ`. -/
theorem finiteUniformizerValue_pow {F : Type*} [Field F] [NumberField F] (χ : HeckeCharacter F)
    (n : ℕ) (v : FinitePlace F) :
    (χ ^ n).finiteUniformizerValue v = χ.finiteUniformizerValue v ^ n := by
  change (χ ^ n) _ = (χ _) ^ n
  rw [ContinuousMonoidHom.pow_apply]

/-- The twist by `χ^n` is the `n`-th power of the twist by `χ`. -/
theorem heckeTwist_pow {F : Type*} [Field F] [NumberField F] (χ : HeckeCharacter F) (n : ℕ)
    (v : FinitePlace F) : heckeTwist (χ ^ n) v = heckeTwist χ v ^ n := by
  rw [heckeTwist, heckeTwist, finiteUniformizerValue_pow, Units.val_pow_eq_pow_val]

/-- The local component of `χ^n` is the `n`-th power of that of `χ`. -/
theorem finiteComponent_pow {F : Type*} [Field F] [NumberField F] (χ : HeckeCharacter F)
    (n : ℕ) (v : FinitePlace F) (x : (FiniteCompletion F v)ˣ) :
    (χ ^ n).finiteComponent v x = χ.finiteComponent v x ^ n := by
  change (χ ^ n) _ = (χ _) ^ n
  rw [ContinuousMonoidHom.pow_apply]

/-- Twisting `ξ · ((ψ η^j) ∘ N)` from `j₀` to `j` multiplies its value at the canonical
uniformizer of a place `w` above `v` by `(η_v(ϖ_v)^d)^(f(w|v))` when
`η_v(ϖ_v)^j₀ η_v(ϖ_v)^d = η_v(ϖ_v)^j`. -/
theorem finiteUniformizerValue_normComp_twist {E E' : Type} [Field E] [NumberField E]
    [Field E'] [NumberField E'] [Algebra E E'] (ξ : HeckeCharacter E') (ψ η : HeckeCharacter E)
    (v : FinitePlace E) (hη : η.IsUnramifiedAt v) (w : FinitePlacesAbove E' v)
    (he : w.1.asIdeal.ramificationIdx (𝓞 E) = 1) (j j₀ d : ℕ)
    (hd : η.finiteUniformizerValue v ^ j₀ * η.finiteUniformizerValue v ^ d =
      η.finiteUniformizerValue v ^ j) :
    (ξ * HeckeCharacter.normComp (L := E') (ψ * η ^ j)).finiteUniformizerValue w.1 =
      (ξ * HeckeCharacter.normComp (L := E') (ψ * η ^ j₀)).finiteUniformizerValue w.1 *
        (η.finiteUniformizerValue v ^ d) ^ w.1.asIdeal.inertiaDeg (𝓞 E) := by
  set ϖ := (CompletionPadic.padicField w.1).canonicalTopologicalData.uniformizerUnit
  set y := AdelicFunctoriality.FiniteExtension.localUnitNorm v w.1 ϖ
  set f := w.1.asIdeal.inertiaDeg (𝓞 E)
  set ζ := η.finiteUniformizerValue v
  have hηy : η.finiteComponent v y = ζ ^ f := by
    rw [← HeckeCharacter.normComp_finiteComponent η v w ϖ]
    exact HeckeCharacter.normComp_finiteUniformizerValue η v w he hη
  have key (m : ℕ) : (ξ * HeckeCharacter.normComp (L := E') (ψ * η ^ m)).finiteUniformizerValue
      w.1 = ξ.finiteUniformizerValue w.1 * (ψ.finiteComponent v y * (ζ ^ f) ^ m) := by
    change (ξ * HeckeCharacter.normComp (L := E') (ψ * η ^ m)).finiteComponent w.1 ϖ = _
    rw [HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply,
      HeckeCharacter.normComp_finiteComponent _ v w ϖ, HeckeCharacter.finiteComponent_mul,
      ContinuousMonoidHom.mul_apply, finiteComponent_pow, hηy]
    rfl
  have hpow : (ζ ^ f) ^ j = (ζ ^ f) ^ j₀ * (ζ ^ d) ^ f := by
    rw [pow_right_comm, ← hd, mul_pow, pow_right_comm]
  rw [key, key, hpow]
  simp only [mul_assoc]

/-- If `χ'_w(ϖ_w) = χ_w(ϖ_w) c^(f(w|v))` at every place `w` above `v`, the Euler polynomial
induced from `χ'` at `v` is the one induced from `χ` evaluated at `c X`. -/
theorem inducedEulerPolynomial_eq_comp {E E' : Type*} [Field E] [NumberField E] [Field E']
    [NumberField E'] [Algebra E E'] (χ χ' : HeckeCharacter E') (v : FinitePlace E)
    (ϖ : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ) (c : ℂ)
    (h : ∀ w : FinitePlacesAbove E' v, ((χ'.finiteComponent w.1 (ϖ w) : ℂˣ) : ℂ) =
      (χ.finiteComponent w.1 (ϖ w) : ℂ) * c ^ w.1.asIdeal.inertiaDeg (𝓞 E)) :
    inducedEulerPolynomial χ' v ϖ = (inducedEulerPolynomial χ v ϖ).comp (C c * X) := by
  unfold inducedEulerPolynomial
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [h w]
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_pow_comp, mul_pow, map_mul, map_pow]
  ring

/-- The exponent of the twist between two weakly induced systems, reduced modulo `p`. -/
theorem twist_exponent {G : Type*} [CommGroup G] {ζ : G} {p : ℕ} (hζ : ζ ^ p = 1)
    (e j₁ j₂ j₀ : ℕ) (h₂ : j₂ < p) (h₀ : j₀ < p) :
    ζ ^ e * ζ ^ (j₁ + p - j₀) * (ζ ^ (j₂ + p - j₀))⁻¹ = ζ ^ ((e + (j₁ + p - j₂)) % p) := by
  rw [mul_inv_eq_iff_eq_mul, ← pow_add, ← pow_add]
  apply pow_eq_pow_of_natCast_eq hζ
  push_cast [Nat.cast_sub (show j₀ ≤ j₁ + p by omega), Nat.cast_sub (show j₂ ≤ j₁ + p by omega),
    Nat.cast_sub (show j₀ ≤ j₂ + p by omega), ZMod.natCast_mod, ZMod.natCast_self]
  ring

/-- The identity at one place: if `A^a = ∏_j B_j` as Euler polynomials and `B_j` is `B_k`
scaled by `c_j`, then `a² w^M tr(A^M) tr(A^(-M))` is the sum over pairs `(j₁, j₂)` of
`(w c_{j₁} c_{j₂}⁻¹)^M tr(B_k^M) tr(B_k^(-M))`. -/
theorem place_identity {n a : ℕ} (A : Eigenvalues n) (B : Fin a → Eigenvalues n)
    (hE : A.eulerPolynomial ^ a = ∏ j, (B j).eulerPolynomial) (k : Fin a) (c : Fin a → ℂˣ)
    (hB : ∀ j, (B j).eulerPolynomial = (B k).eulerPolynomial.comp (C ((c j : ℂˣ) : ℂ) * X))
    (w : ℂˣ) (tw : Fin a × Fin a → ℂˣ) (htw : ∀ kl, w * c kl.1 * (c kl.2)⁻¹ = tw kl) (M : ℕ) :
    (a : ℂ) ^ 2 * ((w : ℂ) ^ M * A.powerTrace M *
        Eigenvalues.powerTrace (A.map fun z => z⁻¹) M) =
      ∑ kl : Fin a × Fin a, ((tw kl : ℂˣ) : ℂ) ^ M * (B k).powerTrace M *
        Eigenvalues.powerTrace ((B k).map fun z => z⁻¹) M := by
  have hP := mul_sum_map_of_eulerPolynomial_pow A B hE (fun z : ℂˣ => (z : ℂ) ^ M)
  have hD := mul_sum_map_of_eulerPolynomial_pow A B hE (fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ) ^ M)
  have hPj : ∀ j, ((B j : Multiset ℂˣ).map fun z : ℂˣ => (z : ℂ) ^ M).sum =
      ((c j : ℂˣ) : ℂ) ^ M * (B k).powerTrace M := by
    intro j
    rw [sum_map_of_eulerPolynomial_comp (B k) (B j) (c j) (hB j), powerTrace_eq_sum_map,
      ← Multiset.sum_map_mul_left]
    simp only [Units.val_mul, mul_pow]
  have hDj : ∀ j, ((B j : Multiset ℂˣ).map fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ) ^ M).sum =
      (((c j)⁻¹ : ℂˣ) : ℂ) ^ M * Eigenvalues.powerTrace ((B k).map fun z => z⁻¹) M := by
    intro j
    rw [sum_map_of_eulerPolynomial_comp (B k) (B j) (c j) (hB j), powerTrace_inv_eq_sum_map,
      ← Multiset.sum_map_mul_left]
    simp only [mul_inv, Units.val_mul, mul_pow]
  rw [powerTrace_eq_sum_map A, powerTrace_inv_eq_sum_map A]
  calc (a : ℂ) ^ 2 * ((w : ℂ) ^ M * ((A : Multiset ℂˣ).map fun z : ℂˣ => (z : ℂ) ^ M).sum *
          ((A : Multiset ℂˣ).map fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ) ^ M).sum)
        = (w : ℂ) ^ M * ((a : ℂ) * ((A : Multiset ℂˣ).map fun z : ℂˣ => (z : ℂ) ^ M).sum) *
          ((a : ℂ) * ((A : Multiset ℂˣ).map fun z : ℂˣ => ((z⁻¹ : ℂˣ) : ℂ) ^ M).sum) := by ring
    _ = (w : ℂ) ^ M * (∑ j, ((c j : ℂˣ) : ℂ) ^ M * (B k).powerTrace M) *
          (∑ j, (((c j)⁻¹ : ℂˣ) : ℂ) ^ M *
            Eigenvalues.powerTrace ((B k).map fun z => z⁻¹) M) := by
        rw [hP, hD]
        simp only [hPj, hDj]
    _ = ∑ kl : Fin a × Fin a, ((tw kl : ℂˣ) : ℂ) ^ M * (B k).powerTrace M *
          Eigenvalues.powerTrace ((B k).map fun z => z⁻¹) M := by
        have hdist : ∀ (x : ℂ) (Xf Yf : Fin a → ℂ),
            x * (∑ j, Xf j) * (∑ j, Yf j) = ∑ j₁, ∑ j₂, x * Xf j₁ * Yf j₂ := by
          intro x Xf Yf
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          simp only [Finset.mul_sum, mul_assoc]
        rw [hdist, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        rw [← htw (j₁, j₂)]
        simp only [Units.val_mul, mul_pow]
        ring

/-- The counting step. Let `N e` be natural numbers with `∑_{e < p} N e = 1`, and suppose that
`a²` is the sum over all pairs `(k, l)` of `N` at `(i_k − i_l) mod p`, where `i_k < p`. Then all
`i_k` are equal: every pair contributes `1`, the diagonal pairs force `N 0 = 1`, so `N` vanishes
off `0` and every difference `i_k − i_l` is `0` modulo `p`. -/
theorem eq_of_sum_pairs {a p : ℕ} (i : Fin a → ℕ) (hi : ∀ k, i k < p) (N : ℕ → ℕ)
    (hN : ∑ e ∈ Finset.range p, N e = 1)
    (hsq : a ^ 2 = ∑ kl : Fin a × Fin a, N ((i kl.1 + p - i kl.2) % p)) (k l : Fin a) :
    i k = i l := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (hi k)
  have hle : ∀ e, e < p → N e ≤ 1 := fun e he =>
    hN ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr he)
  have hcc : ∀ kl : Fin a × Fin a, (i kl.1 + p - i kl.2) % p < p := fun _ => Nat.mod_lt _ hp
  have hall : ∀ kl : Fin a × Fin a, N ((i kl.1 + p - i kl.2) % p) = 1 := by
    by_contra h
    push Not at h
    obtain ⟨kl₀, hkl₀⟩ := h
    have hlt : ∑ kl : Fin a × Fin a, N ((i kl.1 + p - i kl.2) % p) <
        ∑ _kl : Fin a × Fin a, 1 :=
      Finset.sum_lt_sum (fun kl _ => hle _ (hcc kl))
        ⟨kl₀, Finset.mem_univ _, lt_of_le_of_ne (hle _ (hcc kl₀)) hkl₀⟩
    rw [← hsq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one, sq] at hlt
    exact lt_irrefl _ hlt
  have hN0 : N 0 = 1 := by
    have h := hall (k, k)
    simp only [Nat.add_sub_cancel_left, Nat.mod_self] at h
    exact h
  have hNe : ∀ e ∈ Finset.range p, e ≠ 0 → N e = 0 := by
    intro e he hne
    have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp
    have hsplit := Finset.add_sum_erase (Finset.range p) N h0
    rw [hN, hN0] at hsplit
    have hz : ∑ x ∈ (Finset.range p).erase 0, N x = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp hz) e (Finset.mem_erase.mpr ⟨hne, he⟩)
  have hkl : (i k + p - i l) % p = 0 := by
    by_contra hne
    have := hNe _ (Finset.mem_range.mpr (hcc (k, l))) hne
    rw [hall (k, l)] at this
    exact one_ne_zero this
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hkl
  have hk := hi k
  have hl := hi l
  have h2 : p * m < p * 2 := hm ▸ (by omega)
  have h0 : 0 < p * m := hm ▸ (by omega)
  have hm2 : m < 2 := Nat.lt_of_mul_lt_mul_left h2
  have hm1 : 0 < m := Nat.pos_of_mul_pos_left h0
  have hm' : m = 1 := by omega
  rw [hm', mul_one] at hm
  omega

end DescentPairPole

/-- The three limits of pair logarithmic series imply the equality of the twisting exponents in
the descent step of Proposition 4.8 with multiplicity (Henniart 2001, §5.10). -/
def Proposition48DescentPairPoleReductionStatement : Prop :=
  CuspidalSelfPairLogLimitStatement.{0, uV} →
    CyclicBaseChangeTwistSumPairLogLimitStatement.{0, 0, uV, uV} →
    WeakInductionTwistedPairLogLimitStatement.{0, 0} →
    Proposition48DescentPairPoleStatement.{uF, uV}

open DescentPairPole in
/-- Proof of `Proposition48DescentPairPoleReductionStatement`: compare, place by place, the
twisted self-pair series of `T₀` with the twisted self-pair series of one weakly induced system,
and pass to the limit at `s = 1`. -/
theorem proposition48DescentPairPoleReduction :
    Proposition48DescentPairPoleReductionStatement.{uF, uV} := by
  classical
  intro hα hβ hγ Q D hvalid hspaced hprime hsingle
  let _ : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  intro _ r S hr hunit hcsd hmack hstable η hη S₀ T₀ ψ hc₀ hdet hcsd₀ a i s t hi hs ht hid k l
  have : IsGalois Q.E D := hprime.1
  have : IsCyclic (D ≃ₐ[Q.E] D) := hprime.2.1
  set p := Module.finrank Q.E D with hp_def
  have hp : p.Prime := hprime.2.2
  have hp0 : 0 < p := hp.pos
  have hηp : η ^ p = 1 :=
    HeckeCharacter.IsTrivialOnNorm.pow_finrank_eq_one (E := D) hη.isTrivialOnNorm
  have hζp : ∀ v, η.finiteUniformizerValue v ^ p = 1 := by
    intro v
    rw [← finiteUniformizerValue_pow, hηp]
    rfl
  have hfin : ∀ c : ℕ, (η ^ c).HasFiniteOrder := fun c =>
    HeckeCharacter.IsTrivialOnNorm.hasFiniteOrder (E := D) (fun x => by
      rw [ContinuousMonoidHom.pow_apply, hη.isTrivialOnNorm x, one_pow])
  -- The three limits.
  obtain ⟨Uα, hUα⟩ := hα Q.E r T₀ s hs
  obtain ⟨Uβ, hUβ⟩ := hβ Q.E D hp η hη r S₀ T₀ S ψ hc₀ hdet s hs
  have hγc := fun c : ℕ => hγ Q.E Q.E'
    (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i k)) (η ^ c) (hfin c) (r + 1) (t k)
    (ht k)
  choose Uγ hUγ using hγc
  -- The places where every identity holds.
  have hgood : ∀ᶠ v in Filter.cofinite, v ∉ s.exceptional ∧ (∀ j, v ∉ (t j).exceptional) ∧
      (∀ (hs' : v ∉ s.exceptional) (ht' : ∀ j, v ∉ (t j).exceptional),
        s.eulerPolynomial v hs' ^ a = ∏ j, (t j).eulerPolynomial v (ht' j)) ∧
      (∀ j (hv : v ∉ (t j).exceptional),
        IsUnramifiedAbove (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i j)) v ∧
          ∀ ϖ, IsUniformizerFamily v ϖ → (t j).eulerPolynomial v hv =
            inducedEulerPolynomial (Q.ξ * HeckeCharacter.normComp (L := Q.E') (ψ * η ^ i j))
              v ϖ) ∧
      η.IsUnramifiedAt v := by
    filter_upwards [s.exceptional.eventually_cofinite_notMem,
      Filter.eventually_all.mpr fun j => (t j).exceptional.eventually_cofinite_notMem, hid,
      Filter.eventually_all.mpr fun j => (ht j).2,
      HeckeCharacter.cyclicNormKernelUnramifiedOrder Q.E D η hη] with v h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5.1⟩
  set Ubad := (Filter.eventually_cofinite.mp hgood).toFinset with hUbad
  set U : Finset (FinitePlace Q.E) :=
    Uα ∪ Uβ ∪ (Finset.range p).biUnion Uγ ∪ Ubad ∪ s.exceptional ∪ (t k).exceptional with hU
  have hsU : s.exceptional ⊆ U := fun x hx => by
    simp only [U, Finset.mem_union]
    exact Or.inl (Or.inr hx)
  have htU : (t k).exceptional ⊆ U := fun x hx => by
    simp only [U, Finset.mem_union]
    exact Or.inr hx
  have hαU : Uα ⊆ U := fun x hx => by
    simp only [U, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hβU : Uβ ⊆ U := fun x hx => by
    simp only [U, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hγU : ∀ c, c < p → Uγ c ⊆ U := fun c hc x hx => by
    simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc, hx⟩)))
  have hgoodU : ∀ v, v ∉ U → _ := fun v (hv : v ∉ U) => by
    have hb : v ∉ Ubad := fun h => hv (by
      simp only [U, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr h)))
    rw [hUbad, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hb
    exact hb
  -- The identity at one place.
  have hterm : ∀ (e : ℕ) (x : {v : FinitePlace Q.E // v ∉ U} × ℕ) (σ : ℂ),
      (a : ℂ) ^ 2 * term s s (fun v => heckeTwist η v ^ e) hsU hsU x σ =
        ∑ kl : Fin a × Fin a,
          term (t k) (t k) (heckeTwist (η ^ ((e + (i kl.1 + p - i kl.2)) % p))) htU htU x σ := by
    intro e x σ
    obtain ⟨⟨v, hv⟩, m⟩ := x
    obtain ⟨h1, h2, h3, h4, h5⟩ := hgoodU v hv
    set ζ := η.finiteUniformizerValue v with hζ
    let ϖ : ∀ w : FinitePlacesAbove Q.E' v, (FiniteCompletion Q.E' w.1)ˣ := fun w =>
      (CompletionPadic.padicField w.1).canonicalTopologicalData.uniformizerUnit
    have hϖ : IsUniformizerFamily v ϖ := fun w => FiniteAdelicGL.completion_uniformizer_value w.1
    let c : Fin a → ℂˣ := fun j => ζ ^ (i j + p - i k)
    have hB : ∀ j, ((t j).eigenvalues v (h2 j)).eulerPolynomial =
        ((t k).eigenvalues v (h2 k)).eulerPolynomial.comp (C ((c j : ℂˣ) : ℂ) * X) := by
      intro j
      change (t j).eulerPolynomial v (h2 j) = ((t k).eulerPolynomial v (h2 k)).comp _
      rw [(h4 j (h2 j)).2 ϖ hϖ, (h4 k (h2 k)).2 ϖ hϖ]
      apply inducedEulerPolynomial_eq_comp
      intro w
      have he : w.1.asIdeal.ramificationIdx (𝓞 Q.E) = 1 := ((h4 k (h2 k)).1 w).1
      have hd : ζ ^ i k * ζ ^ (i j + p - i k) = ζ ^ i j := by
        rw [← pow_add, Nat.add_sub_cancel' (by have := hi k; omega), pow_add, hζp v, mul_one]
      have hw := finiteUniformizerValue_normComp_twist Q.ξ ψ η v h5 w he (i j) (i k)
        (i j + p - i k) hd
      have hw' := congrArg (fun z : ℂˣ => (z : ℂ)) hw
      simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hw'
      exact hw'
    have key := place_identity (s.eigenvalues v h1) (fun j => (t j).eigenvalues v (h2 j))
      (h3 h1 h2) k c hB (ζ ^ e) (fun kl => ζ ^ ((e + (i kl.1 + p - i kl.2)) % p))
      (fun kl => twist_exponent (hζp v) e (i kl.1) (i kl.2) (i k) (hi kl.2) (hi k)) (m + 1)
    have hcast : ∀ n : ℕ, heckeTwist η v ^ n = ((ζ ^ n : ℂˣ) : ℂ) := fun n => by
      rw [heckeTwist, Units.val_pow_eq_pow_val]
    have hA : (a : ℂ) ^ 2 * ((heckeTwist η v ^ e) ^ (m + 1) * s.powerTrace v h1 (m + 1) *
          dualPowerTrace s v h1 (m + 1)) =
        ∑ kl : Fin a × Fin a, heckeTwist (η ^ ((e + (i kl.1 + p - i kl.2)) % p)) v ^ (m + 1) *
          (t k).powerTrace v (h2 k) (m + 1) * dualPowerTrace (t k) v (h2 k) (m + 1) := by
      simp only [heckeTwist_pow, hcast]
      exact key
    simp only [term]
    rw [← Finset.sum_div, ← Finset.sum_mul, ← hA]
    ring
  -- The identity of series and of normalized series for `σ > 1`.
  have hsum : ∀ (c : ℕ), c < p → ∀ σ : ℝ, 1 < σ →
      Summable fun x => term (t k) (t k) (heckeTwist (η ^ c)) htU htU x σ :=
    fun c hc => (hUγ c U htU (hγU c hc)).1
  have hnorm : ∀ (e : ℕ) (σ : ℝ), 1 < σ →
      (a : ℂ) ^ 2 * normalized s s (fun v => heckeTwist η v ^ e) hsU hsU σ =
        ∑ kl : Fin a × Fin a, normalized (t k) (t k)
          (heckeTwist (η ^ ((e + (i kl.1 + p - i kl.2)) % p))) htU htU σ := by
    intro e σ hσ
    unfold normalized series
    rw [← mul_div_assoc, ← tsum_mul_left, ← Finset.sum_div,
      ← Summable.tsum_finsetSum (fun kl _ => hsum _ (Nat.mod_lt _ hp0) σ hσ)]
    exact congrArg (· / _) (tsum_congr fun x => hterm e x σ)
  -- The limits of the induced side.
  have hlim : ∀ c : ℕ, ∃ n : ℕ, c < p →
      Tendsto (normalized (t k) (t k) (heckeTwist (η ^ c)) htU htU) (𝓝[>] 1) (𝓝 (n : ℂ)) := by
    intro c
    by_cases hc : c < p
    · obtain ⟨n, hn⟩ := (hUγ c U htU (hγU c hc)).2
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose N hN using hlim
  have ha : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fin.pos k).ne')
  have hcard : ∀ z : ℂ, ∑ _kl : Fin a × Fin a, z = (a : ℂ) ^ 2 * z := fun z => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- Summing over the twists: the sum of the twisted series of `t k` is that of `s`.
  have htwistSum : ∀ σ : ℝ, 1 < σ →
      ∑ e ∈ Finset.range p, normalized (t k) (t k) (heckeTwist (η ^ e)) htU htU σ =
        ∑ e ∈ Finset.range p, normalized s s (fun v => heckeTwist η v ^ e) hsU hsU σ := by
    intro σ hσ
    apply mul_left_cancel₀ ha
    calc (a : ℂ) ^ 2 * ∑ e ∈ Finset.range p, normalized (t k) (t k) (heckeTwist (η ^ e))
            htU htU σ
          = ∑ kl : Fin a × Fin a, ∑ e ∈ Finset.range p,
              normalized (t k) (t k) (heckeTwist (η ^ e)) htU htU σ := (hcard _).symm
      _ = ∑ kl : Fin a × Fin a, ∑ e ∈ Finset.range p, normalized (t k) (t k)
              (heckeTwist (η ^ ((e + (i kl.1 + p - i kl.2)) % p))) htU htU σ := by
          refine Finset.sum_congr rfl fun kl _ => ?_
          exact (sum_range_mod_add hp0 (i kl.1 + p - i kl.2)
            (fun c => normalized (t k) (t k) (heckeTwist (η ^ c)) htU htU σ)).symm
      _ = ∑ e ∈ Finset.range p, ∑ kl : Fin a × Fin a, normalized (t k) (t k)
              (heckeTwist (η ^ ((e + (i kl.1 + p - i kl.2)) % p))) htU htU σ :=
          Finset.sum_comm
      _ = ∑ e ∈ Finset.range p,
            (a : ℂ) ^ 2 * normalized s s (fun v => heckeTwist η v ^ e) hsU hsU σ :=
          Finset.sum_congr rfl fun e _ => (hnorm e σ hσ).symm
      _ = (a : ℂ) ^ 2 * ∑ e ∈ Finset.range p,
            normalized s s (fun v => heckeTwist η v ^ e) hsU hsU σ := by rw [Finset.mul_sum]
  have hNsum : ∑ e ∈ Finset.range p, N e = 1 := by
    have h1 : Tendsto (fun σ : ℝ => ∑ e ∈ Finset.range p,
        normalized (t k) (t k) (heckeTwist (η ^ e)) htU htU σ) (𝓝[>] 1)
        (𝓝 (∑ e ∈ Finset.range p, (N e : ℂ))) :=
      tendsto_finsetSum _ fun e he => hN e (Finset.mem_range.mp he)
    have h2 := (hUβ U hsU hβU).congr' (eventually_nhdsWithin_of_forall fun σ hσ =>
      (htwistSum σ hσ).symm)
    have h3 := tendsto_nhds_unique h1 h2
    exact_mod_cast h3
  -- The untwisted pair: the count of pairs.
  have hsq : a ^ 2 = ∑ kl : Fin a × Fin a, N ((i kl.1 + p - i kl.2) % p) := by
    have htw0 : (fun v => heckeTwist η v ^ 0) = fun _ => (1 : ℂ) := funext fun v => pow_zero _
    have h1 : Tendsto (fun σ : ℝ => (a : ℂ) ^ 2 *
        normalized s s (fun _ => 1) hsU hsU σ) (𝓝[>] 1) (𝓝 ((a : ℂ) ^ 2 * 1)) :=
      (hUα U hsU hαU).const_mul _
    have h2 : Tendsto (fun σ : ℝ => ∑ kl : Fin a × Fin a, normalized (t k) (t k)
        (heckeTwist (η ^ ((0 + (i kl.1 + p - i kl.2)) % p))) htU htU σ) (𝓝[>] 1)
        (𝓝 (∑ kl : Fin a × Fin a, (N ((0 + (i kl.1 + p - i kl.2)) % p) : ℂ))) :=
      tendsto_finsetSum _ fun kl _ => hN _ (Nat.mod_lt _ hp0)
    have h3 := tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall fun σ hσ => by
      have h := hnorm 0 σ hσ
      rw [htw0] at h
      exact h)) h2
    simp only [zero_add, mul_one] at h3
    exact_mod_cast h3
  exact eq_of_sum_pairs i hi N hNsum hsq k l

end Langlands.Global.Harris
