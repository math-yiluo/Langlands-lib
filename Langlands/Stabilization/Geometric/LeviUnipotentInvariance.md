# The constant term on unipotent germs modulo conjugation

Arthur, *A stable trace formula. I. General expansions*, §1, pp. 16–18,
requires invariance, central equivariance and support over finitely many
conjugacy classes modulo the central torus. The induction pairing (1.7)
on pp. 22–23 motivates the following consequences for test functions.
The test spaces already incorporate the inverse central character.

`LeviUnipotentInvarianceStatement` assumes the statements
`UnipotentRadicalProduct`, `LeviConstantSupport`, `LeviConstantIncidence`,
`LeviUnipotentSupport`, `ParabolicDistribution`, `HeckeCompactType`,
`LeviConstantInvariant`, `LeviSliceRegular`, `RegularConjugation` and
`LeviInnerDifferences`, with the suffix `Statement` on each name.

Fix Levi integration data $D$, the unipotent radical cells hypothesis $h$,
a set $s$ of source indices and a linear map $C$ from ambient tests to
Levi tests. Assume that $C$ realizes the normalized integrals on $s$ and
extends by zero on all components outside their localization. Assume
unipotent representatives on the ambient group. The ambient test space
lies in the Hecke space for an archimedean compact $H$. For every
$i\in s$, each element of the averaging compact on the corresponding
ambient component $\ell(i)$ must agree at all infinite places with some
element of $H_{\ell(i)}$.

Let $O$ consist of the ambient orbital classes with semisimple class
equal to the identity class on some component of $\ell(s)$. This set is
finite. Form the following four subspaces.

* $N$ is spanned by ambient tests whose topological support misses the
  union of the classes in $O$. Thus this condition detects a germ and
  allows sensitivity to derivatives.
* $P$ is `conjugatePairs` on $\ell(s)$. It is spanned by differences of
  ambient tests whose restrictions are conjugate on each such component.
  The conjugating elements may vary by component, and there is no
  restriction elsewhere.
* $M$ is the common kernel on Levi tests of the entire space `Dunip`
  spanned by the unipotent invariant basis, including nonorbital vectors.
* $R$ is `smoothRelations` on the Levi. Each component restriction lies
  in the span of differences $a(y^{-1}xy)-a(x)$ for regular component
  tests $a$, which need only satisfy the smoothness, support and central
  character conditions of `RegularPart`.

Then $C(N)\subseteq M$ and $C(P)\subseteq R$. Consequently $C$ induces
a unique linear map from ambient tests modulo $N+P$ to Levi tests
modulo $M+R$ with the specified values on representatives. For every
$d$ in the Levi space `Dunip` vanishing on $R$, the values $d(Cf')$ and
$d(Cf)$ agree whenever $f'-f\in N+P$. This is an algebraic statement
about restrictions to the chosen tests. Continuity and membership in
any specified ambient distribution basis space are separate questions.
