# The common exponent of an essentially tempered product

`Langlands.Classification.localFieldEssentiallyTemperedProductExponent` proves
`LocalFieldEssentiallyTemperedProductExponentStatement`. The proof detects the
exponents by integrating one specially chosen matrix coefficient, then applying
the same argument to the smooth dual.

## Removing the tempering twist

Put $G=GL_n(F)$, let $Z$ be its centre, and let $P$ be the standard upper block
parabolic for $B$. Fix the regular Haar measure $\mu$ supplied by
`GeneralLinear.centralQuotientHaar` on $G/Z$. It is right invariant, so its
image $\mu^\vee$ under inversion is also a Haar measure. Take the exponent $e$
in the essential temperedness hypothesis for $\mu^\vee$. The equivalence of
$\pi$ with the product and `nonempty_twist_productEquiv` give temperedness for
$\mu^\vee$ of the normalized product of
$\sigma_i=\rho_i|\det|^{-e}$. Here `determinantNorm_eq` identifies the two
implementations of the residue-normalized determinant character. Each
$\sigma_i$ remains essentially square-integrable and hence admissible. Factor
irreducibility supplies nonzero spaces. The argument does not need the separate
irreducibility hypothesis on $\pi$.

## Testing a weakly contracting block scalar

Write $m$ for the Levi element with scalar $a_i$ on block $i$, and suppose
$|a_i/a_j|\le 1$ whenever $i<j$. Suppose first that the inducing action has a
nonzero eigenvector $x$ for $m$ with eigenvalue $w\in\mathbf C^\times$.
In the half-modulus twisted inflation to $P$ the eigenvalue becomes
$c=\sqrt{\delta_P(m)}w$. By smoothness and the existence of arbitrarily small
compact open subgroups with block Iwahori factorization, choose such a subgroup
$K$ with $P\cap K$ fixing $x$ for this twisted action.

`section_coefficient` uses the section supported on $PK$ with value $x$ at the
identity. Pair its translates against the smooth functional obtained by
integrating over $K$ against a linear form taking $x$ to $1$. For each integer
$t\ge 0$, weak contraction and the factorization give
$K m^t\subseteq (P\cap K)m^t K$. Consequently on $Km^tK$ the absolute
coefficient equals $d |c|^t$, where $d>0$ is the Haar volume of $K$ in $G$.
`inducing_bound` applies `coefficient_bound` from `LocalFieldTemperedProductCells`
to conclude $|w|\le 1$ from temperedness.

For scalar characters $w_i$ of the factors, a pure tensor of nonzero vectors
has eigenvalue $\prod_i w_i(a_i)$. A tensor functional taking value $1$ proves
that this tensor is nonzero. Thus `product_bound` gives
$\prod_i |w_i(a_i)|\le 1$. The smooth contragredient is tempered for $\mu$ by
`IsTemperedModCenter.smoothContragredient_of_inv`. By
`nonempty_contragredient_productEquiv` it is the product of the smooth duals.
These are admissible and nonzero by compact open duality and separation, and
the scalar characters are inverted. Applying the same bound proves equality
in `product_eq`.

## Recovering individual exponents

Fix a uniformizer $u$. In `prefix_test` the first $k$ blocks receive $u$ and
the others receive $1$. These tuples are weakly contracting. Comparing $k=i$
with $k=i+1$ for zero-based $i$ gives $|w_i(u)|=1$.

For each $i$, choose $s_i$ so that $\sigma_i|\det|^{-s_i}$ is square-integrable
modulo the centre. Its unitary central character, multiplied on scalars by
$|\det|^{s_i}$, gives the required $w_i$ and shows that
$|w_i(u)|=|u|^{B_i s_i}$ for block size $B_i$. Since $0<|u|<1$ and $B_i>0$,
`scalar_test` gives $s_i=0$. Hence every $\sigma_i$ is square-integrable for
all the Haar measures required in the conclusion.

## Mathematical origin

The statement page relates this result to S. S. Kudla, *The local Langlands
correspondence: the non-archimedean case*, §2.2, Proposition 2.2.1 and Theorem
2.2.2. The direct proof here combines the coefficient calculation from
`TwoBlockExponentNonUnitarizabilityProof` (motivated by the proof of
A. V. Zelevinsky, *Induced representations of reductive p-adic groups II*,
Proposition 1.11) with the volume argument of
`ProductLeviTemperedExponentNecessityProof` and smooth duality. The argument
uses the local field hypotheses without a restriction on the characteristic.
