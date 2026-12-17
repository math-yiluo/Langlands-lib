# The corrected coefficient in the descent comparison

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, (16)
p. 164, (20) p. 170, (21) p. 172 and p. 173, compares two expansions
term by term. The *Errata* of 3 November 2009, §1, invert the definition
in §3.7 p. 140 and the first equality on p. 171. Equation (21) survives
with these corrections.

## Character coordinates

Let $X$ be finite free over $\mathbb Z$. For the application this is the
character lattice of the connected fixed dual centre of $M'_\epsilon$.
Write $S_1,S_2$ for the images of the first coroot lattice and the
inverse transport of the second. In $\operatorname{Hom}(X,\mathbb C^\times)$
let $K_i$ be the annihilator of $S_i$. In (20) $K_1$ comes from the fixed
centre for $L_\epsilon$ and $K_2$ from pulling back the other fixed centre
under $\widehat\tau_{\rm ad}$, both intersected with the given torus.
The connected fixed centre for $L_\epsilon$ plays the role of $D$.
Assume $D\le K_i$ has finite index in each. `dualIndexRatio` is
$$
  [K_2:D]^{-1}[K_1:D].
$$

`DescentCoefficientStatement` takes a
[simple coroot matching](../Nonstandard/CorootOrbit.md) for a common
finite action $\rho$ and Levi pair $M$. It requires an injection from
$S_1+S_2$ to the second rational coinvariant space modulo the Levi
identifying $S_i$ with `M.S₁`, `M.S₂`, respectively. The latter two
lattices use the forward transport $j_*$ on side one. The injection is
required only on the sum, allowing extra central directions in $X$.

The assertion gives commensurability and the two equalities
$$
 [K_2:D]^{-1}[K_1:D] = [S_1:S_2]^{-1} = \rho.\mathrm{coefficient}(M).
$$
Here $[S_1:S_2]$ counts the index of the intersection in $S_1$ divided
by its index in $S_2$. The first equality is the
[annihilator calculation](../Nonstandard/AnnihilatorIndex.md). The
second uses preservation of both relative indices under injections and
the orbit calculation for the projected coroot lattices.

For real $c_I,c_J$ with $c_J\ne0$ and $c_I/c_J$ as in (20), the last
clause identifies the individual comparison with the paired identity
$$
 c_I s_2=c_J s_1\quad\Longleftrightarrow\quad
 s_1=\rho.\mathrm{coefficient}(M)\,s_2.
$$
The $I$ expansion uses the second stable value. This statement isolates
the passage from (20) to (21) and its use on a pair of values. It assumes
the lattice identification and, for the last clause, the ratio in (20).
It leaves the geometric centre identifications, the derivation of (20)
from the descent coefficients and the stable identity to separate arguments.
