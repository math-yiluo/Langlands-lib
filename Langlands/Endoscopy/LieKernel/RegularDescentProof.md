# Regular descent and the Fourier formula on a transversal

`Langlands.Endoscopy.LieKernel.regularDescent` proves `RegularDescentStatement`
for a kernel satisfying `Kernel.IsKernel`. The orbital values and closed support
come from `RegularDescentLift`. The Fourier identity follows from the expansion
in the kernel hypotheses, the regular-locus theorem on each Cartan and transport
of the self-dual Cartan measure.

Let $y$ be the given regular point, $T$ its rational stabilizer and $U$ the
compact open transversal in its Cartan $\mathfrak t$. For the lifted test $f$
and a regular $x$ put
\[
 A(v)=J(v,f)\,\widehat i(x,v).
\]
`Kernel.J_smul` and invariance of the kernel give $A(g\cdot v)=A(v)$.
The function vanishes outside the rational saturation of $U$.

## Isolating one Cartan

`Descent.cartans_at` replaces the representative of the torus class of $y$ by
$y$ in a list of Cartan representatives. Composition and inversion of the
conjugating elements preserve coverage and uniqueness. For this list, the
expansion of $J(x,\widehat f)$ gives integrability of $A$ on each Cartan with
its self-dual measure.

`Descent.ae_torus` applies `RegularLocusProof.regularLocus` to those Haar
measures. Almost every point on a listed Cartan has the stabilizer of its
representative. If such a point is $g\cdot z$ for $z\in U$, its stabilizer is
$gTg^{-1}$ by `Descent.sends_of_slice`. Uniqueness of representatives therefore
forces the index of $y$. In `Descent.reduce_expansion` all other summands vanish
by almost-everywhere equality of their integrands to zero.

## Cancelling the Weyl order

On $\mathfrak t$ the same stabilizer argument forces $g$ to belong to the
rational normalizer $N(T)$. `Descent.WeylCosets` is the space of left cosets
$T\backslash N(T)$ whose cardinal defines `weylOrder`. Its positive natural
cardinal implies finiteness. `Descent.move` assigns to $Tn$ the linear
automorphism $z\mapsto n^{-1}\cdot z$, which is independent of the
representative since $T$ fixes $\mathfrak t$ pointwise. `Descent.mem_translates`
thus covers the part of the saturation with stabilizer $T$ in $\mathfrak t$.
The translates are disjoint by `Descent.move_disjoint`. Indeed,
$n^{-1}\cdot z=m^{-1}\cdot v$ with $z,v\in U$ implies $z=v$ and $mn^{-1}\in T$.

`Descent.move_measure` uses `OrbitMeasuresProof.selfDual_map` for the restricted
invariant pairing, so each of these automorphisms preserves exactly $dZ_y$.
`Descent.cartan_term` restricts the integral to the union of the translates
using almost-everywhere equality, sums over this finite disjoint union and
changes variables on each piece. Invariance of $A$ gives
\[
 \frac{1}{|T\backslash N(T)|}\int_{\mathfrak t} A(z)\,dZ_y
 =\int_U A(z)\,dZ_y.
\]
Finally the prescribed orbital values identify $A(z)$ on $U$ with
$\widehat i(x,z)\varphi(z)$. Restriction of the integrability supplied by the
expansion and this pointwise equality prove both the required integrability
and the formula for $J(x,\widehat f)$.
