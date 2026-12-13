# Spherical moments for a discrete covering summand of rank two

`KPRankTwoDiscreteMomentStatement` states a spectral input for
[discrete trace comparison](KPRankTwoDiscreteTraceComparisonStatement.md).
It uses the same number field, degree, twist-zero data, topology, coefficient
character, measure, continuous central character, genuine discrete summand
and initial finite set. It requires the same enlargement $S$ and applies to
every exhaustive pairwise orthogonal family $A$ in the indicated packet
containing the given summand. In particular it counts distinct embedded
copies separately. It applies to both cuspidal and residual summands.

## Finite coefficients

Supply any compatible splitting data and Haar measures at $S$ and irreducible
admissible isotypic components for all members of $A$ there. The assertion
provides a type $L$ of linear-side indices. `KPCommonLinearSpectrum` requires
an injection from $L$ into the isobaric data over the number field and
attached spectral systems with pairwise equal Euler polynomials almost
everywhere. This allows multiconstituent supports. It requires no particular
realization of the indices by embedded automorphic representations.

For each $l\in L$ there are irreducible admissible representations of the
local **covers** at $S$ with the specified genuine scalar action. These model
the linear traces after local transfer. Write $p_f(k)$ for the product of
the characters at $S$ for $k\in A\sqcup L$, evaluated using the given Haar
measures. Only anti-genuine Schwartz–Bruhat tests are required, so translation
of the argument by a coefficient multiplies the test value by the inverse
local character.

## Infinite factors and spherical variables

`KPDiscreteSquareComparison` supplies an abstract group $G$, a complex test
space $T$, isometric actions $\sigma_k$ on Hilbert spaces $H_k$ and linear
maps $u_k:T\to\ell^2(\kappa_k,H_k)$. Every joint translate of the images
by the actions on the coordinates is again obtained from one test. Each
$u_i$ for $i\in A$ is nonzero. Whenever there is a nonzero bounded intertwiner
from $\sigma_l$ to $\sigma_i$ with $l\in L$ and $i\in A$, their test maps
have equal norms on every test. No equality of the norms across the whole
family is assumed.

There are real labels $d_k$ and phases $|z_l|=1$. At every label $r$, for
every finite test $f$ and $t\in T$, form
$$
 a_k=\mathbf1_{d_k=r}\,s_k p_f(k)\|u_k(t)\|^2,
 \qquad s_i=1,\quad s_l=-z_l.
$$
`KPDiscreteHeckeMoment` adds auxiliary terms $J$ with coefficients $b_j$.
For each place $w$ outside $S$ there is a complex algebra with characters
$\chi_{kw}$ for all the indices. Their values on each element are uniformly
bounded and their complex conjugates realized simultaneously by one element.
The indices of $A\sqcup L$ have a common character system. Each auxiliary
index differs from that system somewhere. With $c=a\sqcup b$, for every
finite set $U$ of outside places and every family of algebra elements $h_w$,
$$
 \sum_k c_k\prod_{w\in U}\chi_{kw}(h_w)=0
$$
with unconditional convergence. The auxiliary data may depend on $r,f,t$.

## Origin and scope

This is an internal formulation motivated by Flicker, *Automorphic forms on
covering groups of GL(2)*, §4.3 pp. 170–171 and §5.3 pp. 180–181. It retains
spherical tests before isolation and allows a phase for the sign issue on
p. 181. The model for $u_k(t)$ is the family of columns in an orthonormal
basis of a Hilbert–Schmidt operator $B_k(t)$ integrated against a test at
infinity. Its squared norm is the trace of $B_k(t)^*B_k(t)$. For irreducible
unitary actions an intertwiner as above gives unitary equivalence, explaining
the norm condition for consistently normalized integrated operators. This
abstract form of the argument of `ArchimedeanUnitaryCharacterSeparationReduction`
allows a nonsplit group at infinity. The labels model fixed norms as in
`KPHeckeMoment` and need no specified relation to the actions.

The module states the comparison. A trace formula derivation must justify
matching, including local transfer to the cover on the linear side, the
normalizations up to phases, occurrence and multiplicity of the terms,
identification of outside characters, and convergence for the required
tests. In particular one must address the archimedean orbital restriction
in §4.3. See Flicker–Kazhdan, *Metaplectic correspondence*, p. 109 for the
correction at parameter zero and the discussion of arbitrary tests.
