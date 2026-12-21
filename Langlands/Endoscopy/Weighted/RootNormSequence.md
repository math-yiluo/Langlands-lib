# Pairing on a norm-one connecting class

The calculation isolates a quadratic character of the kind used in the
change of splitting invariant in Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, §3.4, pp. 7–8.
It applies to a norm sequence with the following properties.

* On geometric points there are equivariant maps $A\hookrightarrow B$
and $N:B\to C$ with image of $A$ equal to the kernel of $N$.
The action on each element of $B$ is locally constant.
* For a field involution $\tau$ on $L$, a homomorphism from
$(L^\times)^\tau$ onto $C^\Gamma$ is given, along with a lift $b(x)$
of each image to $B$. An element $x$ maps to a norm from $B^\Gamma$
exactly when $x=y\tau(y)$ for some $y\in L^\times$.

`delta` lifts $b(x)^{-1}\sigma(b(x))$ through the inclusion of $A$.
Changing $b(x)$ by an element of $A$ changes this cocycle by a
coboundary. This gives `connecting`, a homomorphism to first cohomology
with locally constant representatives. Its kernel consists precisely
of norms, since a coboundary lets one modify the lift to be fixed.
If Hilbert 90 holds for $B$, a cocycle in $A$ becomes a coboundary
in $B$, and the norm of the trivializing element is fixed. This proves
surjectivity.

Suppose a complex character $\eta$ of the fixed units has kernel the
norm group. Every square is a norm. The pullback of any nontrivial
character of $H^1(\Gamma,A)$ is nontrivial by surjectivity, and its
values and those of $\eta$ are signs. If its value at $y$ is $-1$,
then $\eta(y)=-1$. For every $x$ with $\eta(x)=-1$ the product $xy$
is a norm, forcing the same sign at $x$. Thus the pullback equals
$\eta$. `pair_delta` applies this to the character induced by a torus
complex pairing via `KernelTorusMap`, assuming that restriction is
nontrivial.
