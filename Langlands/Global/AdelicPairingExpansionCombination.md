# Finite linear combinations of unitary pairing expansions

In §7 of Delorme's paper on the spectral theorem of Langlands (2023), the regularized pairing
\(\omega^T_{P_0}\) of Theorem 7.1 (journal p. 25) is the sum over the standard parabolic
subgroups \(Q\) of the terms \(r^T_Q\) of (7.9) (journal p. 25). Each \(r^T_Q\) is the
regularized integral, over the translated cone \(Z+\mathfrak a^G_{Q,-}(T)\) (the negative cone of
\(\mathfrak a_Q^G\) with vertex given by \(T\), translated by a central point
\(Z\in\mathfrak a_G\)) and for the measure of (2.2), of an exponential polynomial
\(X\mapsto\sum_\nu e^{\nu(X)}p_\nu(X)\) on \(\mathfrak a_Q\). The substitution \(X=Z+Y\), with
\(Y\) in the cone \(\mathfrak a^G_{Q,-}(T)\subseteq\mathfrak a_Q^G\), turns the integrand into
\(\sum_\nu e^{\nu(Y)}\bigl[e^{\nu(Z)}p_\nu(Z+Y)\bigr]\): an exponential polynomial on
\(\mathfrak a_Q^G\) whose polynomial coefficients absorb both the central translate and the
central phase \(e^{\nu(Z)}\) (the published display (7.12) omits this phase; the page of the
module `Langlands.Global.AdelicTruncatedEisensteinPairing` discusses it). Write \(I^T_Q\) for the
regularized integral of this exponential polynomial over \(\mathfrak a^G_{Q,-}(T)\) in coroot
coordinates (a closed formula in the exponents and the coefficients of the polynomials). The
measure of (2.2) on \(\mathfrak a_Q^G\) is \(C_Q\) times the coroot-coordinate measure (compare
(7.8), journal p. 24), where \(C_Q\) is the Haar constant of §7; hence \(r^T_Q=C_Q\,I^T_Q\) and
\(\omega^T_{P_0}=\sum_Qr^T_Q=\sum_QC_Q\,I^T_Q\). In the induction step of the proof of
Theorem 7.1 (journal p. 29) the Levi functions are, by K-finiteness, finite linear combinations
of finitely many terms, and the regularized pairing of the combined data must be the same
combination of the regularized pairings of the terms. This module provides that linearity and
the bookkeeping that goes with it: the exponents, the regularity and a bound on the monomial
supports of a combination, and integration of a combination over a parameter on which the
scalars depend integrably.

These are derived facts; the source uses the linearity of \(r^T_Q\) and of \(\omega^T_{P_0}\)
in the data without stating it. The module adds no analytic fact about automorphic forms or
Eisenstein series.

## Data and notation

`F` is a field (`[Field F]`), `G` an affine group scheme over `Spec F` with affine structure
morphism (`IsAffineHom G.X.hom`, `IsAffine G.X.left`), locally of finite type, and `𝓕` a
standard parabolic family of `G` (module `Langlands.Global.AdelicTruncatedEisensteinPairing` and
its imports), with standard indices `Q : StandardIndex F G 𝓕.i 𝓕.ν` and maximal split torus
`𝓕.T`. All objects below come from the module `Langlands.Global.AdelicTruncatedEisensteinPairing`.

- `𝓕.UnitaryPairingExpansion Q` is a finite set `exponents` of complex character parameters
  \(\lambda\) of the parabolic `𝓕.P Q`, each with real part zero (`unitary`), together with a
  function `coefficient` assigning to every parameter a polynomial with complex coefficients in
  the variables indexed by the relative simple roots \(\Delta_Q\) (`𝓕.relativeSimpleRoots Q`).
  Only the coefficients of listed exponents enter the formulas below.
- `e.eval c` is the value
  \(\sum_{\lambda}e^{\sum_\alpha c_\alpha\langle\lambda,\check\alpha_Q\rangle}P_\lambda(c)\) of the
  exponential polynomial at the point \(X=\sum_\alpha c_\alpha\check\alpha_Q\) of
  \(\mathfrak a_Q^G\), in coroot coordinates \(c\), where \(\langle\lambda,\check\alpha_Q\rangle\)
  is `𝓕.corootValue Q λ α` and the sum runs over the listed exponents.
- `e.IsRegular` says that every coroot value \(\langle\lambda,\check\alpha_Q\rangle\) of every
  listed exponent is nonzero.
- `e.regularizedConeIntegral T` is the closed formula
  \(\sum_\lambda e^{\sum_\alpha\varpi_\alpha(T)\langle\lambda,\check\alpha_Q\rangle}
  \,I_\lambda\bigl(P_\lambda(\varpi(T)+\cdot\,)\bigr)\), where \(\varpi_\alpha(T)\) is
  `𝓕.weightCoordinate Q T α`, `polynomialShift` forms the translate \(c\mapsto P(\varpi(T)+c)\),
  and \(I_\lambda\) is `negativeOrthantRegularizedIntegral (𝓕.corootValue Q λ)`, which sends a
  polynomial \(\sum_k P_kc^k\) to \(\sum_kP_k\prod_\alpha(-1)^{k_\alpha}k_\alpha!/
  \langle\lambda,\check\alpha_Q\rangle^{k_\alpha+1}\) (the value \(0\) is used for a division by
  zero, as everywhere in Lean). Where every coroot value is nonzero this is the coroot-coordinate
  regularized integral, over the cone \(\mathfrak a^G_{Q,-}(T)\), of the exponential polynomial
  with the supplied coefficients \(P_\lambda\). It is the \(I^T_Q\) above, and \(C_Q\) times it
  is Delorme's \(r^T_Q\) at the central point \(Z\), when the supplied coefficient of each exponent
  \(\nu\) is the coroot-coordinate form of \(Y\mapsto e^{\nu(Z)}p_\nu(Z+Y)\): the translate by
  \(Z\) of Delorme's polynomial times the central phase \(e^{\nu(Z)}\). With the translate alone
  the formula is in general different: for \(Q=G\) with a nonzero split centre the translated
  cone \(Z+\mathfrak a^G_{G,-}(T)\) is the point \(Z\), and for \(p_\nu=1\) and \(\nu(Z)=i\pi\) the source value \(r^T_G/C_G\) is
  \(-1\), while the coefficient \(1\) gives \(1\).
- `𝓕.regularizedPairing vol e T` is the finite sum over all standard indices `Q` of
  `vol Q` times `(e Q).regularizedConeIntegral T`, that is \(\sum_Q\mathrm{vol}(Q)\,I^T_Q\). It
  is the totalized closed formula; it is Delorme's
  \(\omega^T_{P_0}=\sum_Qr^T_Q=\sum_QC_Q\,I^T_Q\) where all coroot values of the listed
  exponents are nonzero, the supplied expansions are Delorme's exponential polynomials in the
  form just described (central translate and central phase included), and the weights `vol Q`
  are the Haar constants \(C_Q\).

## The combination

For a finite type `Ix` (`[Fintype Ix]`), scalars `a : Ix → ℂ` and expansions
`e : Ix → 𝓕.UnitaryPairingExpansion Q`, the definition
`UnitaryPairingExpansion.combination a e` is the expansion \(\sum_ia_ie_i\):

- its exponents are the union over `i` of the exponents of `e i`; every one of them is unitary
  because it is listed by some `e i`;
- the coefficient of \(\lambda\) is the sum, over the `i` whose expansion `e i` lists
  \(\lambda\), of `a i` times the coefficient of \(\lambda\) in `e i`.

The test "listed by `e i`" makes the coefficient independent of the values that `e i` assigns
to parameters it does not list.

## The statement

`PairingExpansionCombinationStatement 𝓕` is the conjunction of three clauses, for every finite
type `Ix` of terms.

1. **Linearity of the regularized pairing.** For weights `vol`, scalars `a`, families of
   expansions `e i Q` (one for each term and each standard index) and a cutoff `Tp : V 𝓕.T`,
   the regularized pairing of the family `Q ↦ combination a (fun i => e i Q)` at `Tp` equals
   \(\sum_ia_i\) times the regularized pairing of `e i` at `Tp`.
2. **Exponents, regularity, supports.** For one standard index `Q`, scalars `a` and expansions
   `e i` of `Q`: the exponents of `combination a e` are exactly the union of the exponents of
   the `e i`; if every `e i` is regular then so is the combination; and for every parameter
   \(\lambda\), the monomials of the coefficient of \(\lambda\) in the combination lie in the
   union, over the terms `i` and the exponents \(\mu\) listed by `e i`, of the monomials of the
   coefficient of \(\mu\) in `e i`. The exponent set and this bounding set of monomials depend
   only on the `e i`, not on `a`; the actual supports of the coefficients of the combination can
   be smaller, for instance when some scalars vanish or terms cancel.
3. **Integration in the scalars.** For one standard index `Q`, expansions `e i` of `Q`, a
   measurable space `Ω` with a measure `mΩ` and scalars `c : Ω → Ix → ℂ` such that every
   function `ω ↦ c ω i` is integrable: for every parameter \(\lambda\) and monomial `mo`, the
   function sending `ω` to the coefficient of `mo` in the coefficient of \(\lambda\) of
   `combination (c ω) e` is integrable; and for every point `x` in coroot coordinates,
   \(\int_\Omega(\text{combination }(c\,\omega)\,e).\mathrm{eval}\,x\,d\omega
   =\sum_i\bigl(\int_\Omega c\,\omega\,i\,d\omega\bigr)\,(e_i).\mathrm{eval}\,x\).

The statement is about one arbitrary standard parabolic family; the induction step of the
proof of Theorem 7.1 needs it for the family of a Levi subgroup \(M_Q\), where the scalars are
the coefficients of a K-finite decomposition and the integral in clause 3 is an average over a
compact group.

## The proof

`pairingExpansionCombination` proves the statement from the following lemmas.

- `UnitaryPairingExpansion.exponents_combination` holds by definition, and
  `UnitaryPairingExpansion.isRegular_combination` takes, for a listed exponent of the
  combination, a term `e i` that lists it.
- `UnitaryPairingExpansion.coeff_coefficient_combination` computes the coefficient of a
  monomial in the coefficient of \(\lambda\) of the combination: it is the sum over `i` of
  `a i` times the coefficient of that monomial in the coefficient of \(\lambda\) in `e i`, for
  the `i` that list \(\lambda\), and zero for the others (`MvPolynomial.coeff_sum`,
  `MvPolynomial.coeff_smul`). From it,
  `UnitaryPairingExpansion.support_coefficient_combination_subset` shows that a monomial outside
  a set `σ` containing all relevant supports has coefficient zero, and
  `UnitaryPairingExpansion.support_coefficient_combination_subset_biUnion` takes for `σ` the
  union of the supports.
- `UnitaryPairingExpansion.eval_combination`: the value of the combination is
  \(\sum_ia_i\) times the value of `e i`. The sum over the union of the exponents of terms that
  vanish off the exponents of `e i` is reindexed as a sum over `i` of sums over the exponents
  of `e i` (the private lemma `sum_biUnion_ite_mul`, by `Finset.sum_comm` and
  `Finset.sum_filter`), and evaluation of polynomials is linear.
- `UnitaryPairingExpansion.regularizedConeIntegral_combination`: the same for the regularized
  cone integral. The closed formula `negativeOrthantRegularizedIntegral z` is additive and
  homogeneous in the polynomial (the private lemmas `negativeOrthantRegularizedIntegral_add`,
  which rewrites both sides as sums over the union of the two supports, and
  `negativeOrthantRegularizedIntegral_smul'`), so it is a complex-linear map (the private
  definition `negativeOrthantRegularizedIntegralLinear`); `polynomialShift` is an algebra map
  and hence linear too.
- `regularizedPairing_combination`: the set of standard indices is finite (its elements are
  subsets of the finite set of simple relative roots of the maximal split torus); the finite
  sum over `Q` and the sum over `i` are exchanged (`finsum_sum_comm`) and the scalars are taken
  out (`mul_finsum`).
- `UnitaryPairingExpansion.integrable_coeff_coefficient_combination`: by
  `coeff_coefficient_combination` the function is a finite sum of functions that are either
  `ω ↦ c ω i` times a constant or zero.
- `UnitaryPairingExpansion.integral_eval_combination`: by `eval_combination` the integrand is
  the finite sum of `c ω i` times the constants `(e i).eval x`; integrate term by term
  (`integral_finsetSum`, `integral_mul_const`).

## Source

Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: (7.8) on journal p. 24; (7.9), (7.12) (whose display omits the central phase discussed
above) and Theorem 7.1 on journal p. 25 define \(r^T_Q\) and \(\omega^T_{P_0}\); journal p. 29 applies the
induction hypothesis to the finitely many terms obtained from K-finiteness. The linearity
statements of this module are not written out in the source.
