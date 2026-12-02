# Centre adjointness for regularized Levi integrals

`Langlands.Global.LeviRegularizedPairingCentreAdjointStatement` states the adjunction
\[
B_Q^T(z\phi,\psi)=B_Q^T(\phi,z^*\psi)
\]
on the regular exponent domain. Here \(B_Q^T\) is the value at \(\omega=0\) of the
meromorphic continuation in `ArthurTruncation.HasRegularizedLeviTruncatedInnerProduct`.
The statement compares two supplied values at the same truncation parameter, measure,
and weight.

## Hypotheses

The ambient data consist of a connected reductive group \(G/F\) with the standard
parabolic family from a maximal split torus \(T\) and a generic cocharacter, the
relative root reflection data, and the bijective restriction of real character
parameters from the minimal parabolic to \(T\). The maximal compact subgroup \(K\)
is Iwasawa for all standard parabolics and is compatible with the positive torus
in the Siegel setup. The definition of automorphy uses the ambient smooth structure,
the infinite part of \(K\), and a closed matrix realization of \(G\). For these fixed
data one real threshold \(c_0\) works for all the inputs below. The parameter \(t\)
satisfies \(\alpha(t)>c_0\) for each simple relative root \(\alpha\) of \(G\).

Let \(Q\) be standard, with Levi component \(M_Q\). The functions \(\phi,\psi\) are automorphic on
\(Q(F)U_Q(\mathbb A)\backslash G(\mathbb A)\), with \(A_Q\)-central exponents \(x,x'\)
satisfying \(x+\overline{x'}=0\). Their product with conjugation in the second factor has
trivial \(A_Q\)-exponent. The pairing uses a Haar measure on \(M_Q(\mathbb A)\) and a
continuous compactly supported real weight \(\beta\) in the \(A_Q\) coordinates.
The \(K\)-measure is Haar probability. With the split Haar measure expressed as
Lebesgue measure \(dy\) in the chosen coordinates, the comparison to Lapid's
norm-one integral has the factor \(\int \beta(y)\,dy\). The statement allows an
arbitrary value of this factor.

## Exponent domain

For each standard \(R\subseteq Q\), supply finite constant-term decompositions
into polynomial orbits with a common degree bound and unnormalized labels
\(\lambda_{R,j},\lambda'_{R,j'}\). The restriction of those constant terms to
\(m\mapsto mk\) gives the constant terms of the Levi slices at \(R\cap M_Q\).
In fact, \(U_R=U_Q\rtimes(U_R\cap M_Q)\), and \(U_Q(\mathbb A)\)-invariance removes
the integral over its rational quotient with Haar probability. Restricting the
polynomial orbits, then grouping coincident labels and discarding zero terms,
accounts for the exponents of every slice. The Lean test ranges over every
supplied pair of labels, including labels of zero summands.

Write \(\Delta_Q\) and \(\Delta_R\) for the simple roots of \(M_Q\) and \(M_R\),
respectively, in \(T\). For each \(\alpha\in\Delta_Q\setminus\Delta_R\), the edge
vector \(H\in\mathfrak a_R^Q\) has zero evaluations on \(\Delta_R\), zero projection
to \(\mathfrak a_Q\), and \(\gamma(H)=\delta_{\alpha,\gamma}\) on
\(\Delta_Q\setminus\Delta_R\). These are the normalized vectors dual to the
simple roots of the relative chamber. For \(R=Q\) there are no edge vectors to test.
The required nonvanishing for each pair \((j,j')\) is
\[
(\lambda_{R,j}+\overline{\lambda'_{R,j'}}-2\rho_R)(H)\ne 0
\]
where the evaluation uses the character duality map at \(R\).
`relativeTruncatedInnerProductExponent` first applies
\(\mathrm{id}-\operatorname{pr}_{\mathfrak a_Q}\), which fixes \(H\).

The determinant character of the action on \(\operatorname{Lie} U_R\)
is the product of those on \(\operatorname{Lie} U_Q\) and
\(\operatorname{Lie}(U_R\cap M_Q)\). On character logarithms this gives
\(2\rho_R=2\rho_Q|_R+2\rho_{R\cap M_Q}\), with the last term the modulus exponent
inside \(M_Q\). The first term vanishes on \(\mathfrak a_R^Q\). Thus the evaluated
sum is the pair of Levi exponents each normalized by subtracting
\(\rho_{R\cap M_Q}\), with the second conjugated. These are the evaluations
of \(\lambda+\mu\) on the \(\varpi^\vee\) of Jacquet–Lapid–Rogawski, §12,
applied to the bilinear pairing with the conjugated second form. They are also
the values at \(\omega=0\) of the linear forms defining Lapid's possible pole
hyperplanes for the chamber integrals. [Jacquet–Lapid–Rogawski, §12](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=35), [Lapid, §5.2](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=329)

## Differential action

For \(z\) in the centre of the complexified enveloping algebra of
 \(M_Q(F_\infty)\), the statement takes an affine Levi with a smooth structure and
the commutator law for its directional derivatives. The action on \(\phi\) at \(g\) is obtained by applying
`plotSmoothEnvelopingAction` to the smooth function \(m_\infty\mapsto\phi(m_\infty g)\)
and evaluating at \(1\). The smoothness and this formula are hypotheses for both
differentiated functions at every \(g\). On each slice \(m\mapsto\phi(mk)\) this gives the right
enveloping action by \(z\). Indeed, moving the increment past \(m\) conjugates the
operator by \(m\), and conjugation fixes the centre as expressed in
`AdelicEnvelopingCenterConjugationStatement`. The second function is differentiated
by `adelicCenterAdjoint` of \(z\), with complex conjugation on scalars, the minus
sign on real Lie algebra generators, and reversal of products.

## Provenance

The pairing is Lapid's regularized integral on \(M_Q\), integrated over \(K\).
Lapid and Jacquet–Lapid–Rogawski state finite-adelic invariance. In Zydor's
Theorem 4.1(4) the regularized period is equivariant under the full adelic
subgroup. For the diagonal \(M_Q\subset M_Q\times M_Q\), the cocharacters
in §0.2 are diagonal, so the parabolics of the product used in the theorem are
\(S\times S\) for \(S\) standard in \(M_Q\). Restricted to the diagonal the two
copies of each root impose the same inequalities. In §4.5 the net exponent
\(\lambda+\rho_P-2\rho_{P\cap M_Q}\) for \(P=S\times S\) is the
unnormalized exponent of the product restricted to the diagonal minus the
modulus exponent of \(S\) in \(M_Q\). This gives the edge test above for the
tensor of the Levi slice with the conjugated second slice.

To deduce adjunction by differentiation of the diagonal period, one needs to
identify its constant truncation coefficient with the value at \(\omega=0\) of
Lapid's continuation, with matching Haar measures. One also needs to justify
passing the right Lie derivatives through that coefficient on local smooth
translates. With these comparisons, diagonal equivariance gives the sum of
the two infinitesimal generator actions equal to zero under the bilinear
period. Iterating gives the sign and reversal on words, and conjugation in the
second factor yields the Hermitian adjoint. This comparison accounts for the
archimedean assertion in the proposition.

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, §5.2, printed p. 320, and §7, printed p. 324.
  Registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`. [Clay volume, PDF p. 329](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=329)
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*,
  J. Amer. Math. Soc. 12 (1999), 173–240, §12, printed pp. 207–208.
  Registered as `jacquet-lapid-rogawski-1999-periods`. [Journal PDF, p. 35](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=35)
- M. Zydor, *Periods of automorphic forms over reductive subgroups*,
  Theorem 4.1(1)–(4), arXiv:1903.01697v2 (2019), pp. 32–33.
  Registered as `zydor-2019-periods-reductive-subgroups-v2`. [arXiv PDF, p. 33](https://arxiv.org/pdf/1903.01697v2#page=33)
