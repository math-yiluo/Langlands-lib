# Isolating a constituent in a twisted trace comparison

The multiplicity-one argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Proposition 4.1.3,
p. 81, compares the actions on a common irreducible constituent of two
modules. The following test-function construction is a way to make this
comparison when the other terms have no subquotient isomorphic to that
constituent.

Let $\pi,\rho,\sigma$ be admissible representations of a locally compact
Hausdorff totally disconnected group, with $\pi$ irreducible and absent
as a subquotient from $\rho$ and $\sigma$. Given any test function $f$,
`isolate_trace` supplies a single test function $g$ with

$$
\operatorname{tr}(\pi(g)A)=\operatorname{tr}(\pi(f)A),\qquad
\operatorname{tr}(\rho(g)B)=\operatorname{tr}(\sigma(g)C)=0
$$

for **all** linear endomorphisms $A,B,C$ of the respective carriers.

## Group algebra calculation

For $v\ne 0$ in $\pi$ and $w$ in $\rho$, the maps $a\mapsto\pi(a)v$ and
$a\mapsto\rho(a)w$ on the complex group algebra are the orbit maps.
The former is onto by irreducibility. If the kernel of the latter lay in
its kernel, the former would factor through the subrepresentation generated
by $w$, exhibiting $\pi$ as a subquotient. The proof constructs this map
using a linear section and checks equivariance on lifts.

Thus some $a$ kills $w$ and has $\pi(a)v\ne 0$. Left multiplication by
another element makes it fix $v$. To preserve finitely many vectors,
assume $a$ fixes the previous ones and kills $w$. Find $b$ killing $w$
and fixing the residual $v-\pi(a)v$. Then $a+b(1-a)$ still kills $w$,
fixes the previous vectors and fixes $v$. To kill finitely many vectors at
once, take them as one tuple in a finite power of $\rho$.
`IsSubquotient.of_piRepresentation` ensures that $\pi$ remains absent.
Applying the result to bases gives `separate_spaces`.

## Integrated action

`translateTest` forms the linear combination of left translates with
coefficients from the group algebra. The integrated action on this test
is composition on the left by the corresponding group algebra action.
Admissibility makes the integrated images finite dimensional. Apply
`separate_spaces` to preserve the image in $\pi$ and kill the one in
$\rho$. Repeat with the resulting test for $\pi$ and $\sigma$. The second
step preserves the zero action in $\rho$, so taking finite-rank traces
gives the result.
