# Cuspidality, support modulo the center and admissibility

`Langlands.Aubert.General.RepresentedParabolic.RationalCuspidalSupportStatement`
concerns a connected reductive group over a nonarchimedean local field $F$.
Write $H=G(F)$ with its rational point topology and $Z=Z(H)$ for the full
group-theoretic center. Let $A$ be a smooth complex representation of $H$.

* `HasZeroProperJacquetCoinvariants` requires the ordinary Jacquet quotient
  $A_{U(F)}$ to vanish for each proper rational parabolic $P$ with geometric
  unipotent radical $U$. The subgroup acting on $A$ is the image on rational
  points of the composite $U\to P\to G$. Proper means the inclusion of $P$
  is not an isomorphism. The quotient by the span of $u x-x$ is zero exactly
  when its underlying type is subsingleton. No Levi or modulus character is
  part of this condition.
* Given a maximal split torus and a generic cocharacter, this condition is
  equivalent to vanishing for the standard unipotent radicals indexed by
  subsets of the simple relative roots omitting at least one root. For an
  empty simple system there are no such tests.
* Under this vanishing condition, for any finite family of $x_j\in A$ and
  smooth dual vectors $\ell_j$, the set
  $$\bigcup_j\{gZ\mid \ell_j(A(g)x_j)\ne 0\}$$
  is compact in $H/Z$. Each summand is `coefficientSupportModCenter`, the
  **image** of the nonzero locus under the quotient map. The coefficient is
  evaluated upstairs, so no descent of values or choice of central character
  is required. The union gives one common compact bound, also for a singleton.
* If $A$ is moreover irreducible, $A^K$ is finite-dimensional over $\mathbb C$
  for each open subgroup $K$ of $H$, in particular for compact open $K$.

## Mathematical sources and scope

Henniart and Vignéras, arXiv:2010.06462v3, Definition 4.1 (p. 15) gives the
Jacquet vanishing condition. Propositions 4.10(ii) (p. 16) and 3.10
(pp. 9–10) give the implication to support compact modulo the center through
$Z$-compactness, and Proposition 4.10(iv) (p. 17) gives the admissibility
conclusion in the irreducible case used here. The term cuspidal here refers
to Definition 4.1. The subquotient condition of Definition 4.5 is not assumed.
See also Renard, *Représentations des groupes réductifs p-adiques*, VI.2.1,
definition, first remark and theorem (a) to (b) (pp. 137–139), and VI.2.2
(p. 140), for the standard tests and the complex representation setting.

The formulation combines these consequences for complex coefficients. The
standard tests use rational conjugacy of proper parabolics and their radicals.
The exact compact image formulation uses right invariance under an open
subgroup fixing the vector, which makes the projected support closed. The
finite-family assertion then follows from finite unions. These refinements
require neither irreducibility for the support bound nor unitarity.
