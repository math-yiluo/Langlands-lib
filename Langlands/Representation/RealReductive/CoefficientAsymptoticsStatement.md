# Asymptotics of centre-finite, \(K\)-bifinite smooth functions

`Langlands.RealReductive.CoefficientAsymptoticsStatement` concerns a scalar smooth
function \(f\) on a linear real reductive group of inner type. The right
differential action of \(Z(\mathfrak g_{\mathbb C})\) generates a finite-dimensional
space from \(f\), and the \(K\times K\)-translates of \(f\) span a finite-dimensional
space. Evaluating a basis of that space packages \(f\) as a component of a
finite-dimensional spherical function in the sense of Casselman and Miličić.
The centre-finite condition can also be expressed by a finite-codimensional
annihilator ideal in \(Z(\mathfrak g_{\mathbb C})\). The bridge from inner type to
the Harish-Chandra class is `RealReductiveGroup.isHarishChandraClass`.

## Expansions

For a minimal parabolic pair \(P_0\) the function at \(k_1\exp(H)k_2\) has an
absolutely convergent expansion on the open positive chamber, with terms

\[
p_{\lambda}(k_1,k_2;H)\,e^{(\lambda-\rho_{P_0})(H)} .
\]

The coefficient polynomials have a common degree bound. Every exponent with a
nonzero coefficient is a leading exponent minus a sum of positive restricted
roots, and there are finitely many leading exponents. This is the expansion of
Casselman–Miličić, Theorem 5.6 and Remarks 5.5 and 5.7, printed pp. 890–892,
expanded in powers of the simple-root coordinates. The source uses its
negative chamber and unshifted exponents. Inverting the chamber and adding
\(\rho_{P_0}\) to the resulting raw exponents gives the convention here.

For a standard pair \(P\), the expansion in \(H_P\in\mathfrak a_P\) at
\(k_1\exp(H_P)m k_2\), with \(m\in{}^{0}Z_G(A_P)\) fixed, has terms
\(p_\mu(k_1,m,k_2;H_P)e^{(\mu-\rho_P)(H_P)}\). Its convergence region is
sufficiently far from the chamber walls for the fixed \(m\). The face
expansion comes from the expansions near the walls in Casselman–Miličić,
Lemma 6.1 and Theorem 6.2, printed pp. 894–895, using the Cartan
decomposition of the zero Levi to handle a general \(m\). For \(H=H_P+H_M\)
in the open minimal chamber, with \(H_M\) orthogonal to \(\mathfrak a_P\)
and \(m=\exp H_M\), the \(\mu\)-term is the sum of the minimal terms over
\(\lambda|_{\mathfrak a_P}=\mu\). This is Langlands, §4, equations
(4.3)–(4.4), p. 64 of the UBC typesetting. The restriction
\(\rho_{P_0}|_{\mathfrak a_P}=\rho_P\) accounts for the matching
normalization.

## Bounds and integrability

Casselman–Miličić, Theorem 7.1, printed pp. 898–899, gives the equivalence
between \(\operatorname{Re}\lambda(H)-\rho_{P_0}(H)\leq\eta(H)\) for every
leading exponent and a polynomial times \(e^{\eta(H)}\) bound uniform on the
closed chamber. Equivalence of norms in the finite-dimensional space of
compact translates makes the estimate uniform also in \(k_1,k_2\).

For a unitary character of the split centre, the strict inequalities
\(\operatorname{Re}\lambda(H)<(1-2/p)\rho_{P_0}(H)\) on the noncentral
closed-chamber rays characterize \(L^p\) integrability on \(^{0}G\).
Casselman–Miličić, Theorem 7.5, printed pp. 903–906, formulates the criterion
modulo the full centre \(Z(G)\) and assumes a unitary character of that
centre. The product \(^{0}G\times A_G\simeq G\) gives
\(G/Z(G)\simeq{}^{0}G/C\), where \(C=K\cap Z(G)\) is compact.
For a function with a unitary full central character, its absolute
value descends to this quotient. Integration over \(C\) transfers the
\(L^p\) condition to \(^{0}G\). The Cartan integration density accounts
for the factor \(2\rho_{P_0}\).

Under the split-central hypothesis, the action of \(C\) on the
finite-dimensional space of compact translates gives a finite sum of
character components. Each inherits the split-central character and
therefore has a unitary full central character. The compact averaging
projections preserve \(L^p(^{0}G)\), and their sum recovers the function.
The same projections on the finite-dimensional spherical expansion
act on its coefficients through the compact arguments. The support
over all compact arguments is the union of the supports of the
components. Each exponent is a leading exponent minus a sum of
positive roots, so the strict closed-chamber inequality holds on a
support if it holds on its leading exponents. Testing each component
therefore gives the strict criterion on the union of supports.

For the coefficients in `SquareIntegrableCoefficientDecayStatement`, one
can apply the criteria to the restriction to \(^{0}G\), whose centre is
compact. Compact translates remain in \(L^2\), and unitarity on \(K\) expresses
them using the finite-dimensional compact orbits of the two vectors. The
centre of \(U(\mathfrak g_{0,\mathbb C})\) maps into
\(Z(\mathfrak g_{\mathbb C})\) because the complementary split Lie algebra is
central. At \(p=2\) the finitely many leading real exponents are strictly
negative on the unit directions of the closed chamber of \(^{0}G\).
Combining that strict bound with the growth criterion gives exponential
decay relative to \(e^{-\rho(H)}\), up to a polynomial. The lower bound for
the spherical function and the Cartan formula for the length then give
the order-zero Schwartz estimates.

## References

- W. Casselman and D. Miličić, *Asymptotic behavior of matrix coefficients of
  admissible representations*, Duke Mathematical Journal 49 (1982), 869–930.
- R. P. Langlands, *On the classification of irreducible representations of
  real algebraic groups*, 1973, §4, UBC typesetting.
