# Auxiliary characters and their signs

The proof of Arthur, Proposition 7.2.1, pp. 398–399, adds an
unramified line of order dividing two for each odd rank. Mok,
Proposition 8.3.1(ii)(b), p. 237 and proof on p. 238, uses enough
distinct tame characters at nonsplit auxiliary places. `LateLinesStatement`
gives local parameters for both choices. It takes a `TameCocycle` of
positive order $n$ as input, as in `LateTameStatement` with $n=q+1$.
Write $D$ for the additive degree, $P$ for the wild subgroup and $\chi$
for the cocycle.

* There exists a continuous nontrivial quadratic character with value
  $(-1)^{D(w)}$.
* For each complex unit $s$ with $s^2=1$ there is an ordinary line
  with value $s^{D(w)}$ and orthogonal sign.
* For any quadratic character $\eta$ whose kernel is the even-degree
  subgroup, choose $m\le n$ and signs $s_j$ independently for
  $0\le j<m$. There are pairwise distinct local parameter classes on
  this subgroup with representatives of value
  $\chi(w)^j s_j^{D(w)/2}$ and conjugate sign $s_j$. The conjugation
  datum `quadraticLAction` uses the same lift as `quadraticAction`.

Each line is an irreducible bounded `LRep` with trivial Deligne action.
`TameFactor` tests triviality on $P$ or its preimage in the kernel of
$\eta$. These are the factor conditions in `AuxiliaryPlace.TameAt`.
Identifying an upper Weil group with the even-degree subgroup in an
unramified quadratic extension and assembling cuspidal parameters are
separate from the statement.

The formulas come from the degree and the Kummer cocycle. Conjugation
by any odd-degree lift inverts the restriction of the cocycle and its
square has cocycle value one. Half the degree of that square is odd,
so the line has the required sign in the exchange identity. Evaluating
on the full-order inertia witness distinguishes all the exponents.
