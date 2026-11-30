# Reduction of the continuation of the full-source Bruhat summands

The module `Langlands.Global.AdelicFullSourceBruhatContinuationReduction` derives
`EisensteinFullSourceBruhatContinuationStatement` (module
`Langlands.Global.AdelicEisensteinWeakBruhatReduction`; Lapid 2011, Proposition 4 and (12))
from two premises:

- `IntertwiningSquareIntegrableExpansionStatement` (module
  `Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement`): on a regular region,
  an intertwining operator applied to a square-integrable induced form is a finite combination
  of fixed square-integrable induced forms. The coefficients are meromorphic, with one domain
  of holomorphy containing the imaginary axis;
- `RelativeEisensteinImaginaryContinuationStatement` (module
  `Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement`): relative
  Eisenstein series of square-integrable induced forms between nested standard parabolics
  continue meromorphically, are holomorphic on a domain containing the imaginary axis, and are
  automorphic there.

It states the implication as `FullSourceBruhatContinuationReductionStatement` and proves it as
`fullSourceBruhatContinuationReduction`. It does not prove either premise.

## Notation

The data are those of `EisensteinFullSourceBruhatContinuationStatement`: a number field \(F\),
a group scheme \(G\) over \(F\), a standard parabolic family `fam`, standard indices \(I\) and
\(Q\), standard Bruhat constant term data `b` for \((P_I,P_Q)\), a subgroup \(K\) of
\(G(\mathbb A)\) with the Iwasawa property for \(P_I\) and for the minimal standard parabolic,
maximal compactness of \(K\) and of its inverse images in all standard Levi subgroups, a closed
matrix representation `rho`, smoothness of \(G\), a square-integrable induced form
\(\varphi\in\mathcal A^2_{P_I}\), and a root presentation `r` of \(P_I\) with split tori. (The
statement itself names the second index \(J\); in this module \(J\) is the target index of a
Bruhat piece.)

For a full-source index \(w\) (`b.FullSourceIndex`: the source intersection of the Bruhat
piece is \(P_I\)), write \(J\) for its target index `b.targetIndex w`, a standard index below
\(Q\), and \(L\) for `intrinsicStandardIndex Q J`, the index of \(P_J\cap M_Q\) in the
intrinsic standard family of \(M_Q\). The summand `b.summand hKmin w φ λ` is the relative
Eisenstein series, over \(P_J(F)\backslash P_Q(F)\), of the intertwining value
`b.intertwiningValue hKmin w φ λ` (`summand_eq_relativeEisensteinSeries`).

## Results

`StandardParabolicFamily.NestedLeviParabolic.relativeEisensteinSeries_fintype_sum_mul`. For a
nested presentation `t`, a finite type \(\kappa\), functions \(f_i\) and scalars \(\beta_i\):
if the relative series of every \(f_i\) is summable at every argument, then the relative series
of \(\sum_i\beta_i f_i\) is \(\sum_i\beta_i\) times the relative series of \(f_i\). The proof
exchanges the finite sum with the unconditional sum.

`AdelicGroupPoints.IsIwasawaCompact.parameterTwist_fintype_sum_mul`. The parameter twist
\(f\mapsto f\cdot e^{\langle\lambda,H_P\rangle}\) of a finite linear combination is the linear
combination of the twists.

`StandardParabolicFamily.StandardBruhatConstantTermData.fullSourceBruhatSummandContinuation`.
Under the two premises, for one full-source index \(w\) there are a function \(f\) of
\(\lambda\in X^*(P_I)\otimes\mathbb C\) with values in functions on \(G(\mathbb A)\) and a set
\(D_w\) of parameters such that \(D_w\) contains the imaginary axis; \(\lambda\mapsto
f(\lambda)(g)\) is meromorphic in linear coordinates with domain of holomorphy \(D_w\) for every
\(g\); for some \(R\), \(f(\lambda)\) is the summand at \(w\) for every \(\lambda\) that is
\(R\)-regular for `r`; and \(f(\lambda)\) is automorphic on
\(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\) at every imaginary \(\lambda\).

`fullSourceBruhatContinuationReduction` proves `FullSourceBruhatContinuationReductionStatement`.

## Proof of the per-index theorem

Fix a full-source index \(w\). \(K\) has the Iwasawa property for \(P_J\), since it has it for
the minimal standard parabolic (`isIwasawaCompact_of_le`).

1. *Intertwining model.* `fullSourceBruhatIntertwiningModel` gives a Weyl conjugation
   \(c : M_J\to M_I\) by the chosen lift of \(w\) and a linear equivalence \(e\) from the
   parameters of \(P_I\) to those of \(P_J\), equal to `transportedParameter`. \(e\) maps
   imaginary parameters to imaginary parameters. For every \(\lambda\) the intertwining value
   of \(\varphi\) is the twist by \(e(\lambda)\) of the intertwining operator
   \(T(\lambda)\varphi\) for the pair \(P_I\), \(P_J\). This needs only the left invariance of
   \(\varphi\) under \(U_I(\mathbb A)M_I(F)\), which a square-integrable induced form has.
2. *Expansion.* `IntertwiningSquareIntegrableExpansionStatement`, applied to \(P_I\) with `r`,
   \(P_J\) with the presentation of the family, \(c\), the Levi retraction of \(P_J\) and
   \(K\), gives finitely many \(\psi_1,\dots,\psi_n\in\mathcal A^2_{P_J}\), coefficients
   \(\mathrm{co}_i\) meromorphic with one domain of holomorphy \(D\) containing the imaginary
   axis, and \(R_0\) such that \(T(\lambda)\varphi=\sum_i\mathrm{co}_i(\lambda)\psi_i\) for every
   \(R_0\)-regular \(\lambda\).
3. *Relative continuation.* `RelativeEisensteinImaginaryContinuationStatement`, applied to
   \(J\le Q\), the target presentation of the Bruhat piece and each \(\psi_i\), gives
   \(E_i\), domains \(D_i\supseteq i\mathfrak a_{P_J}^*\) and radii \(R_i\). Let \(R_L\) be an
   upper bound of the finitely many \(R_i\) (one exists also when \(n=0\)).
4. *Regularity transfer.* `StandardBruhatConstantTermData.transferRegularity` (module
   `Langlands.Global.AdelicRelativeBruhatRegularPatch`) gives a threshold \(S_L\) such that,
   for every \(\lambda\) that is \(S_L\)-regular for the standard presentation of \(P_I\), the
   restriction to \(P_J\cap M_Q\) of `transportedParameter` at \(\lambda\) is
   \(R_L\)-regular for the intrinsic presentation of \(P_J\cap M_Q\) in \(M_Q\).
   `rootPresentationRegularityComparison`, applied with the identity of \(P_I\), gives
   \(S_0\) such that every \(\lambda\) that is \(S_0\)-regular for `r` is \(S_L\)-regular for
   the standard presentation.
5. *Definition.* Put
   \[
     f(\lambda)(g)=\sum_{i=1}^n\mathrm{co}_i(\lambda)\,E_i(e(\lambda))(g),\qquad
     D_w=\bigcap_{i=1}^n\bigl(D\cap e^{-1}(D_i)\bigr)
   \]
   (with \(D_w\) the whole space when \(n=0\)). \(D_w\) is open and dense in coordinates, as a
   finite intersection of such sets; preimages under the linear equivalence \(e\) preserve
   this. Each term is meromorphic with domain \(D\cap e^{-1}(D_i)\), by composition with \(e\)
   and multiplication, hence with the smaller domain \(D_w\). A finite sum of functions
   meromorphic with domain \(D_w\) is meromorphic with domain \(D_w\). \(D_w\) contains the
   imaginary axis because \(D\) does and \(e\) maps imaginary parameters into
   \(i\mathfrak a_{P_J}^*\subseteq D_i\).
6. *Agreement.* Take \(R=\max(R_0,S_0)\) and \(\lambda\) \(R\)-regular for `r`. Then
   \(\lambda\) is \(R_0\)-regular, and by step 4 \(e(\lambda)\) has \(R_L\)-regular, hence
   \(R_i\)-regular, intrinsic parameter for every \(i\). By steps 1 and 2 the summand is the
   relative series of the twist by \(e(\lambda)\) of \(\sum_i\mathrm{co}_i(\lambda)\psi_i\).
   The twist is linear, and the relative series of each twisted \(\psi_i\) is summable by step
   3, so the relative series is linear on this combination. By step 3 each relative series
   is \(E_i(e(\lambda))\), so the summand is \(f(\lambda)\).
7. *Automorphy.* At an imaginary \(\lambda\), \(e(\lambda)\) is imaginary, so each
   \(E_i(e(\lambda))\) is automorphic on \(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\) by step
   3. Automorphic functions on this quotient form a complex subspace
   (`automorphicSubmodule`), so the finite combination \(f(\lambda)\) is automorphic.

## Proof of the reduction

Choose, for each of the finitely many full-source indices \(w\), the function and domain of
the per-index theorem. Take \(D=\bigcap_w D_w\), which contains the imaginary axis and is open
and dense in coordinates as a finite intersection. Each continuation, meromorphic with domain
\(D_w\), is meromorphic with the smaller domain \(D\). For the radius take an upper bound of
the finitely many radii, so a parameter that is regular for it is regular for each of them.

## Scope

The continuation of each summand is built from the premises' continuations; it is not shown
to be unique. Agreement with the summand is asserted only on a regular region for `r`. The
imaginary axis is contained in the domain of holomorphy, but the module says nothing else
about where the singularities lie.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society
  (2011), pp. 309–331. Proposition 4 (§6, p. 321) gives the Bruhat expansion of the constant
  term along \(Q\). (12) (p. 322) separates the summands
  \(E^Q_{Q_w}(\cdot,M(w,\lambda)\varphi,w\lambda)\) with \(w\in\Omega(P;Q)\), the full-source
  indices treated here. Proposition 6 (§8, p. 329) gives holomorphy of Eisenstein series with
  square-integrable data on the imaginary axis. The first premise corresponds to two results
  of Lapid's §2 (pp. 311–312). The Working hypothesis gives the finite-dimensional range: near
  each point, a root-hyperplane multiple of \(M(w,\lambda)\varphi\) is holomorphic with values
  in a fixed finite-dimensional subspace of \(\mathcal A^2_Q\). Holomorphy on the imaginary
  axis comes after it: the functional equations make \(M(w,\lambda)\) unitary, hence
  holomorphic, for \(\lambda\in i\mathfrak a_P^*\) (Lapid refers to Mœglin–Waldspurger
  IV.3.12). Lapid works with parabolics that are standard for one fixed minimal parabolic and
  with one maximal compact subgroup in good position. The premise is broader: it allows
  independently presented parabolics and every maximal compact subgroup with both Iwasawa
  decompositions. The Markdown of `AdelicIntertwiningSquareIntegrableExpansionStatement`
  discusses this scope and records the extension as an additional assumption of that premise.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal
  of the American Mathematical Society (2024), Theorem 2.3.
  [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995), II.1.7 and IV.1.11.
  [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
