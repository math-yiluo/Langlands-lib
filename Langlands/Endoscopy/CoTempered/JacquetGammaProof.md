# Factoring the gamma quotient at the two outer strings

`JacquetGamma.Expansion.ratio` compares the two gamma quotients using the
separate expansions in [`JacquetGamma.Expansion`](JacquetStepA.md). It
uses `RawZetaStatement` and the punctured equality in `JacquetZetaStatement`
under `InitialZetaStatement`.

With $t=d+2k$ and $c=d-1+k$, the string of length $t$ splits into the
central string of length $d-2$ and two strings of length $k+1$ at doubled
centers $c$ and $-c$. `string_append` proves this by splitting a finite
product and shifting the indices. Applied with $k=0$ the same calculation
extracts the two outside singletons of a length-$d$ string. The central
string can be empty. `cancel_singles` cancels the $m-1$ pairs of outside
singletons against the ordinary factors. It needs nonvanishing only for
that pair, supplied on a punctured neighborhood by `regular`.

The two remaining string-to-segment quotients are identified by `segment`.
For doubled GL weight $a$ and spectral class $z$, let $U_r(a)$ denote
`rawZetaTerm q z a r s`. Then `raw_outer` proves

$$
U_{k+1}(a+c)U_{k+1}(a-c)=U_t(a)/U_d(a).
$$

Using `rawZetaTerm_euler` from [JacquetZetaProof](JacquetZetaProof.md),
`euler_shift` moves each doubled center from the GL weight to the Euler
argument. The two pairs of endpoints become $(d-1,t-1)$ and $(1-t,1-d)$.
The opposite shifts cancel in the product of powers by `scale_pair`, leaving
exponent $2k=(t-1)-(d-1)$. The base is nonzero since $q>1$ and $z$ is
unitary. This also covers $k=0$.

`raw_pair` multiplies over the spectral multiset and all GL weights, using
the reflection clause of `RawZetaStatement`. The punctured equality from
`JacquetZetaStatement` then identifies this quotient with `jacquetProduct`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.4,
pp. 129–131, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
