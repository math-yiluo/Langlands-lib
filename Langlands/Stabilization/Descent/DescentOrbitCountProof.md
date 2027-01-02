# Coverage by signed twist orbits at equality

`descentOrbitCount` proves [DescentOrbitCountStatement](DescentOrbitCount.md).
For a realized row `W` and a valid cycle `D` for component `i`, assume
`D.ReturnBounds`, a simultaneous numbering at positive scale $a$, the two
signed root counts `EnoughRoots` and saturation of `D.R` for the same kind
at the ambient simply connected dimension. Then every absolute root of
`W` has type 1 and lies in the twist orbit of an ambient lift of a signed
index of the second group. These are the two clauses of
[FullConfiguration](DescentFullConfiguration.md).

This is a counting argument for the root-system step in the equality
analysis of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.6.1, pp. 378–379 and III.6.2, p. 382. The proof uses
the given reduction and makes no assertion about the existence of a
numbering or the identification of the torus parameter.

## Type 1 across the row

Write $\theta$ for `W.twist`, $p(x)$ for its minimal period at $x$ and
$C$ for `W.cartan`. The index equivalence `W.index` intertwines the two
permutations of the absolute roots and identifies their Cartan pairings.
Thus `Geom.period_eq`, `Geom.short_iff` and `RootOrbit.Twist.S_eq` give

$$
 x\text{ has a double restriction among the roots}
 \quad\Longleftrightarrow\quad
 \sum_{m=0}^{p(x)-1} C(x,\theta^m x)=1.
$$

The corrected Galois action preserves this sum. It commutes with the
twist, hence preserves the minimal period, and `gal_cartan` preserves
each summand. `Full` excludes every even $A$ host, so `ReturnBounds.ordinary`
rules out a double on the selected factor. `Cycle.Valid.transitive`,
applied to the saturation hypothesis, places each ambient root in a
Galois translate of that factor. Consequently `Short` fails everywhere.
A root with a half restriction would give an index with orbit sum $1$
by `Geom.long_iff`, hence a short root by `Geom.short_orbitOf`.
This rules out `Long` as well.

## Counting on one absolute factor

Since the partner of every index $j$ has scale $1$, `Row.Realized.scale`
gives $b(j)=p(\mathrm{ambient}(j))$. The numbering exhibits a simple
index with $b(j)=a$ in every possible case. As a positive integral period,
$a$ is at least one.

Let $J_b$ consist of the signed indices in `signedComponent i` of scale
$b$, so $c(b)=|J_b|$ is `rootCount T i b`. For $r=2$ or $3$ the proof
maps the disjoint union

$$
  J_a\ \sqcup\ (J_{ra}\times\{0,\ldots,r-1\})
  \longrightarrow D.\mathrm{factor}
$$

by taking the ambient lift on the first summand and the indicated twist
power of the lift on the second. `Cycle.Valid.signed` puts every such
lift in the sweep of the factor. The factor has period one by saturation,
so every nonnegative twist power preserves it. An integral power also
acts by a nonnegative power since the permutation acts on a finite set.
This proves that the map lands in the factor.

An equality of images gives equal indices by `left_inj` after undoing
one power. Since $a<ra$, the two summands cannot meet. For a given
index in $J_{ra}$ the first $r$ iterates are distinct because its
minimal period is $ra\ge r$. Thus the map is injective.

`factor_bound` uses the numbering of the absolute base in `HasShape`
and the dimension identity `Cycle.Valid.dim` to compare its size with
$c(a)+r c(ra)$. In each row the lower bound on this sum equals the
number of absolute roots in the factor.

| Kind | Host | $r$ | Lower bound from `EnoughRoots` | Dimension less rank |
| --- | --- | --- | --- | --- |
| `BC n` | $D_{n+1}$ | 2 | $2n(n-1)+4n$ | $2n(n+1)$ |
| `CB n` | $A_{2n-1}$ | 2 | $2n+4n(n-1)$ | $2n(2n-1)$ |
| `BC 2` | $A_3$ | 2 | $4+8$ | $12$ |
| `F4` | $E_6$ | 2 | $24+48$ | $72$ |
| `G2` | $D_4$ with triality | 3 | $6+18$ | $24$ |

The `CB n` row includes the other name for the rank-two case. The
orthogonal option for `CB 2` in `Full` would require $D_3$, whereas
`HasShape` requires $m\ge4$ for an orthogonal host $D_m$.

The injection is therefore surjective by finite cardinality. Its
images belong to `W.left` by `left_iff`, so every root of the chosen
factor belongs to `W.left`.

## Transporting coverage

For a Galois element $\sigma$, `gal_left` expresses the translate of an
ambient lift as a twist power of the lift at the translated index. If
the original root has exponent $n$ and the lift changes by exponent
$m$, commutation with the twist gives exponent $n+m$. Thus membership
in `W.left` passes to every Galois translate of the factor. Applying
`Cycle.Valid.transitive` again and reading `left_iff` gives the required
signed index and integral exponent for every absolute root.
