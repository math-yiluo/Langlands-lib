# Coordinate projections and finite approximation

MW IV.2.2 chooses a basis of elliptic distributions adapted to stable and
unstable subspaces. Each of the two corresponding Paley–Wiener subspaces
consists of families vanishing on the other part of the basis. On p. 446
the proof passes from families supported on one basis vector to the entire
subspace by finite truncations and closedness.

For Paley–Wiener data $P$ on any index set $I$ and $s\subseteq I$,
`P.supported s` consists of the families zero outside $s$. The operator
`P.project s` preserves the functions in $s$ and sets the rest to zero.
On each fixed-radius stage the operator `P.projectStage s r` decreases or
preserves every full seminorm, since each weighted value either stays the
same or becomes zero. This proves continuity on the stage. Composing
with the stage inclusion and using the universal property of the locally
convex inductive limit proves continuity of `P.project s`.

`PW.PaleyWienerProjectionStatement` asserts that `P.supported s` is closed,
that the subspaces for $s$ and its complement are complementary and that
the two projections sum to the identity.

For the approximation assertions assume `P.FiniteSublevels`, meaning that
$\{i\in I : d(i)\le R\}$ is finite for each real $R$. This makes explicit
the finiteness used in applying the rapid decay condition to a tail. It
must be checked for the actual basis and its infinitesimal character sizes.
Then every family is the unconditional sum of its one-coordinate projections,
meaning that the net of finite partial sums converges in `P.Space`. Moreover,
if a closed complex submodule contains all families supported on $\{i\}$
for each $i\in s$, it contains `P.supported s`.

These analytic statements isolate the approximation step in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
IV.2.2, pp. 445–447, using the topology of IV.1.3. The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
