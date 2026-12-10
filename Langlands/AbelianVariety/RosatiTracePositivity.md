# Positivity of the Rosati involution at a prime invertible in the field

The module `Langlands.AbelianVariety.RosatiTracePositivity` proves the positivity of the
Rosati involution, Mumford, *Abelian Varieties*, 2nd ed. (1974), §21, printed p. 192, over
an algebraically closed field `K` of any characteristic. The trace used is the trace on
the rational `ℓ`-adic Tate module, for any prime `ℓ` invertible in `K`. In particular the
result holds in positive characteristic `p`, with `ℓ ≠ p`.

The Library's `Langlands.AbelianScheme.Rosati.positivity` (module
`Langlands.AlgebraicGeometry.Picard.RosatiPositivityProof`) proves the same positivity for
the `2`-adic trace over algebraically closed fields of characteristic zero. This module
follows the same route, with an arbitrary invertible prime `ℓ` in place of `2`. It also
replaces the steps that use characteristic zero:

- the isogeny degree is computed as a Tate-module determinant
  (`Langlands.AbelianScheme.EndomorphismEulerDegree.endomorphismEulerDegree_eq_tateDet`,
  valid at primes invertible in the field);
- a quasi-inverse of the polarization is obtained without separability arguments
  (`exists_integral_inverse`).

Everything is in the namespace `Langlands.AbelianVariety.RosatiTrace`.

## The trace

For an abelian scheme `A` over `Spec K` and a prime `ℓ`:

- `closureTrace A ℓ a` is the trace over `ℚ_[ℓ]` of the action of `a : End0 A` on the
  rational `ℓ`-adic Tate module at the geometric point `Scheme.specAlgebraicClosure K`
  (`Tate.PrimeAdic.rationalEndAction`). `closureTrace_add` and `closureTrace_smul` say it
  is `ℚ`-linear.
- `rationalTate_rank`: if `A` has relative dimension `g` and `(ℓ : K) ≠ 0`, this Tate
  module is finite-dimensional of dimension `2g`
  (`Tate.PrimeAdic.geometricPrimeAdicRank`); hence `closureTrace_one : closureTrace A ℓ 1 = 2g`.
- `rationalEndAction_homToHom0`: on an actual endomorphism `α`, the rational action is the
  Tate map of `α`.
- `isIsogeny_of_det_ne_zero`: an endomorphism whose Tate determinant is nonzero is an
  isogeny, and its degree at every point equals that determinant. This uses
  `endomorphismEulerDegree_eq_tateDet` and `endomorphismEulerDegree_eq_zero_of_not_isogeny`.

## Polarization data

Let `P : Prerequisites`, `W : DualData A`, `hadd : W.Additivity P` and `lam : A ⟶ W.dual P`
with `HasRationalInverse P W lam`.

- `exists_integral_inverse`: some integer `N ≠ 0` and homomorphism `μ : A^∨ ⟶ A` satisfy
  `μ = N λ⁻¹` rationally and `μ ≫ lam = N • 𝟙`. Take an integral multiple of the rational
  inverse (`Rationalization.exists_integral_multiple`); the composite is checked after the
  injective map `homToHom0` to rational homomorphisms
  (`Tate.ofHom_injective_of_multiplicationIsogeny`).
- `det_comp_inverse`: if the Tate module has dimension `2g`, the Tate determinant of
  `(n • lam + f ≫ lam ≫ f^∨) ≫ μ` is `N^{2g}` times the characteristic polynomial of
  `-(f^† f)` evaluated at `n`.

## The trace formula and positivity

Now let `K` be algebraically closed and `(ℓ : K) ≠ 0`, and let `lam` be the Mumford
homomorphism of an ample line bundle `L`, given by an
`AmpleMumfordIsogeny.AmpleMumfordPresentation P K A W lam`. Write `χ_f(n)` for the Euler
polynomial of `f^* L ⊗ L^n` (`coherentEulerPolynomial`).

- `key_identity`: for `g > 0` and `A` of relative dimension `g`, twice the coefficient of
  `n^{g-1}` in `χ_f` equals its coefficient of `n^g` times `closureTrace A ℓ (f^† f)`.

  Proof: for all large `n`, `n λ + f^∨ λ f` is an isogeny of degree `χ_f(n)²`
  (`MumfordPicardClass.eulerDegree`). Its composite with `μ` has Tate determinant
  `N^{2g} · charpoly(-f^† f)(n)` (`det_comp_inverse`). By `isIsogeny_of_det_ne_zero`, that
  determinant is the degree of the composite. Degrees multiply along `λ` and along
  `N • 𝟙` (`finrank_comp_of_isIsogeny`). So `deg λ · charpoly(-f^† f)(n)` and `χ_f(n)²`
  agree for infinitely many `n`, hence as polynomials. Here `deg λ ≠ 0`, because the top
  coefficient of `χ_f` is nonzero. Comparing the two leading coefficients
  (`two_mul_coeff_pred_eq`) gives the identity, as the subleading coefficient of a
  characteristic polynomial is minus the trace.
- `trace_formula`: `(top coefficient of χ_L) · closureTrace A ℓ (f^† f)` equals
  `2 ·` the mixed Euler coefficient of `L` and `f^* L`. This follows from `key_identity`
  for `f` and for `𝟙 A` (where `f^† f = 1` and the trace is `2g`), using the expansion of
  Euler coefficients (`euler_facts`, `mixed_pullback_id`, `mixed_self_eq`).
- `trace_involution_mul_self_pos` (**positivity of the Rosati involution**): for every
  nonzero `a : End0 A` there is a rational `r > 0` with
  `algebraMap ℚ ℚ_[ℓ] r = closureTrace A ℓ (involution P W hadd lam a * a)`.

  Proof: write `n a = α` with `α` an actual endomorphism and `n ≠ 0`. Then `α ≠ 0`, so
  `g > 0` (`hom_eq_zero_of_relativeDimension_zero`). The mixed Euler coefficient of `L` and
  `α^* L` is positive (`mixedLineBundleEulerCoefficient_pos_pullback`), and so is the top
  coefficient of `χ_L` (`lineBundleEulerPolynomial_topCoeff_pos`). By `trace_formula`,
  `n² · tr(a^† a)` is their positive rational quotient, times `2`.

This is Mumford's formula `Tr(a^† a) = (2g / (L^g)) (L^{g-1} · a^* L)` and his argument
that it is positive (p. 192). The intersection numbers appear here as Euler polynomial
coefficients.
