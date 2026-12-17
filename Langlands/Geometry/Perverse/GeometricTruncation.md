# Perverse truncation and the geometric fibre

Let $X$ be a separated scheme of finite type over a finite field $k$,
let $\ell$ be a prime distinct from the characteristic of $k$, and put
$P=\pi^*$ for $\pi:X_{\bar k}\to X$. Use the middle t-structures of
[the bounded constructible categories](TStructure.md) on both schemes.
`Langlands.Geometry.Perverse.GeometricTruncationStatement` asserts that for
all $n\in\mathbf Z$ there are natural isomorphisms
$$
 P\,{}^p\tau_{\le n}\simeq {}^p\tau_{\le n}P,\qquad
 P\,{}^p\tau_{\ge n}\simeq {}^p\tau_{\ge n}P,\qquad
 P\,{}^pH^n\simeq {}^pH^n P.
$$
The first identifies the arrows to $P$ and the second identifies the arrows
from $P$. The third compares the complexes underlying the objects of the two
hearts. All three comparisons are in the geometric derived category.

The assertion is derived from the truncation formalism and middle perversity
of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), §§1.3 and 2.2, applied in the finite field setting of §5.1.
Indeed, preservation of both bounds means that pulling back a truncation
triangle produces a truncation triangle of the pullback. Applying the two
comparisons at zero to the shifted complex gives the last isomorphism since
$P$ commutes with shifts.
