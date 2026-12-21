# The outside Hecke action and the selection rule

`selectionAgreement` proves `SelectionAgreementStatement` of
`Langlands.Stabilization.Spectral.SelectionAgreement`. The source is
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, printed pp. 1205–1206
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
We use the character of the outside Hecke algebra on p. 1205. The
condition of p. 1206 is scalar action of every bi-invariant test on the
level invariants. For mass one on the level, the test $1_{KgK}$ acts by
$\sum_{xK\subseteq KgK}\rho(x)$.

## Comparing representatives

Let $A$ be the outside group, $K$ its compact open level and $D$ the
image of $K$ in the full group. `sum_transversal_eq` compares any two
finite transversals $s,t$ of $DgD/D$. For each $x\in s$ there is a unique
$y\in t$ with $y^{-1}x\in D$, and then $\rho(x)v=\rho(y)v$ for a
$D$-fixed vector. The proof sums this equality over the matching pairs in
both orders, using `sum_one_coset` to evaluate the inner sums.

For $g\in A$, `rep` sends a class $q\in K/(K\cap gKg^{-1})$ to the
ambient image of $k_qg$, where $k_q$ is the chosen representative.
`rep_rel` uses `cosetPoint_injective` and injectivity of the subgroup
inclusion to identify equality of these classes with equality modulo $D$
on the right. It implies injectivity of `rep`. The image is a transversal
by `rep_transversal`, since $k g l$ belongs to the coset indexed by the
class of $k$ for $k,l\in K$.

## From the basis to every test

`hasSphericalCharacter_iff_away` applies `HasSphericalCharacter` to this
transversal. Reindexing by `rep` gives exactly the formula of
`heckeOperator_apply_out` for the action of `doubleCoset K g` by
`doubleCoset_smul`. The eigenvector equation extends by `span_doubleCoset`
and linearity to the entire level algebra. Conversely, apply the equation
to `doubleCoset K g` and use `sum_transversal_eq` for the given transversal.
This argument needs neither smoothness of the whole representation nor a
finite-dimensional fixed space.

Finally `mem_levelSelectedParts_iff_fixed` characterizes the canonical
isotypic parts by irreducibility, existence of a nonzero fixed vector,
infinitesimal character and the double-coset equations. The proof replaces
the level by the image of $K$ and applies the equivalence just proved.
The resulting condition includes every qualifying discrete isotype,
including residual ones, and makes no assertion about the separate
induced terms.
