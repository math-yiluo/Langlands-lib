# A common splitting level for finite coefficients

Fix a number field $F$ with algebraic closure $K$, and write $\Gamma$ for its
absolute Galois group. For a finite abelian group $A$ with locally constant
orbit maps and a locally constant normalized two-cocycle $c$ on $\Gamma$ with
values in $A$, we need a single finite quotient through which to compare
$c$ with a lattice-valued construction. The following is an internal
finite-level argument for the character presentation in `ThetaResolution`.

`Theta.Splitting` records four conditions at an index $i$. The integer $n$
at that index kills $A$, its open normal subgroup $U$ acts trivially on $A$
and fixes every value of every character $A\to K^\times$, and $c$ factors
through $(\Gamma/U)^2$.

To obtain this at a tower stage, `exists_splitting` takes the joint map on
$\Gamma^2$ with coordinates $c(\sigma,\tau)$, the tuple $(\sigma a)_a$ and
the tuple $(\sigma(\chi(a)))_{\chi,a}$. Finite abelian duality makes the
index set of characters finite. Every coordinate is locally constant, using
also the discrete Galois module of algebraic units $K^\times$ (all nonzero
elements of $K$). The open normal subgroup lemma for a finite power of a
profinite group therefore gives simultaneous factorization. Exhaustiveness
of the tower gives a stage refining that subgroup with order divisible by
$|A|$. Comparing $(\sigma,1)$ with $(1,1)$ on the subgroup gives the two
triviality assertions, and Lagrange's theorem gives the exponent condition.

`Splitting.characterAction` descends the action
$(\sigma\chi)(a)=\sigma(\chi(\sigma^{-1}a))$ to the quotient $Q=\Gamma/U$.
Both triviality assertions enter the proof. Applying `exists_presentation`
with this action gives `Splitting.presentation`, a finite free lattice $X$
with a $Q$-action, a presentation $R$ of the characters and the identity
$$R(\bar\sigma x)(\sigma a)=\sigma(R(x)(a)).$$
