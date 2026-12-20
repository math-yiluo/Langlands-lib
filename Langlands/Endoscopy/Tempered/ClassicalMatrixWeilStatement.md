# Numerical Weil data for classical matrix Lie algebras

`Langlands.Endoscopy.Tempered.ClassicalMatrixWeilStatement` gives a linear
algebra construction for the numerical comparison in AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.3
(Lemmas D.3.1–2, pp. 185–188) and D.5 (pp. 189–195). The construction
includes the small ranks without any dimension assumption.

Work over a `PadicField` in `Type` with its topological data, an additive
character $\psi$ and a self-dual measure $\mu$. The spaces carry their
finite-dimensional module topologies. `ClassicalTriple` specifies the three
matrix trace pairings $\beta,\beta_1,\beta_2$ together with their Cartan
line lists $C,C_1,C_2$. It records the matrix families as well as the ranks.

* A split symplectic or split odd orthogonal family of rank $m+n$ can be
  paired with two members of the same family of ranks $m,n$.
* A symplectic group of rank $m+n+1$ can be paired with a symplectic group
  of rank $m$ and an even orthogonal group of rank $n+1$.
* An even orthogonal group of rank $m+n+2$ can be paired with two even
  orthogonal groups of ranks $m+1,n+1$ when the discriminant parameter
  divided by the product of their parameters is a square. For an unchanged
  even orthogonal group with an empty factor on either side, the empty Lie
  algebra is modeled by the rank-zero symplectic Lie algebra.
* Unitary sizes $m+n,m,n$ use one common quadratic field extension.

Suppose a linear equivalence identifies $\beta'$ with the orthogonal sum of
$\beta_1,\beta_2$. Write $E$ for `CartanLines.tateProduct` at $\psi,\mu$.
The Whittaker comparison is a hypothesis, with $\Delta_{\rm spl}\ne0$ and
$$
\Delta_w = \frac{E(C)}{E(C_1)E(C_2)}\Delta_{\rm spl}.
$$
Then there exist `WeilData` for $\psi,\beta,\beta'$ with the given
$\Delta_w$, both splitting factors equal to $\Delta_{\rm spl}$, and
minimal torus epsilon values $E(C)$ and $E(C_1)E(C_2)$ at $\psi$. Both
numerical `Kottwitz` identities hold. The common torus epsilon function is
the endoscopic one, $Q=q$ and $Q'=q'$, and the endoscopic complement
splits into complementary isotropic subspaces for $Q'$.

The comparison uses auxiliary quadratic spaces. It does not construct an
admissible transfer of tori, identify the forms with canonical bracket
forms, or prove the assumed Whittaker comparison.
