# Recovering the quadratic field and the inverse pair

`dihedralFibre` proves [`DihedralFibreStatement`](DihedralFibre.md).
Fix an active datum $e$ and a pair over the ambient class $c$. Assume
the given quadratic coordinates label $e$ by the field of the pair.
Let $\chi$ satisfy `CharacterOn` for this field, with $\chi$ and
$\chi^{-1}$ reading the first and second torus classes respectively.
If a character $\psi$ satisfies `CharacterOn` for the field of an active
datum $d$ and reads a class over $c$ at $d$ using the same coefficient
embedding, then $d=e$ and $\psi=\chi$ or $\psi=\chi^{-1}$.

The application is to the fibre in Arthur, *The Endoscopic Classification
of Representations*, §3.3, p. 143, (3.3.9)–(3.3.10), with the identity
quotient, in the split type (a) case of Labesse and Langlands,
*L-indistinguishability for SL(2)*, pp. 766, 773–775, Proposition 6.7.
The argument uses the matching law in `QuadraticCoordinates` and
Frobenius density independently of any multiplicity formula.

## Comparing Frobenius values

At one active datum, `reads_unique` takes a representative of each of
two classes read by the same character. Their torus coordinates agree at
almost all places. Outside a further finite set the coordinate is
injective, so the representatives are equivalent for the Hecke class
quotient. Applied to the two distinct classes of the given pair, this
proves $\chi\ne\chi^{-1}$.

For the subgroup $H$ fixing a quadratic field put
$$
 A_{H,\chi}(x)=\begin{cases}
  1+\chi(x)+\chi(x)^{-1}& x\in H,\\
  -1& x\notin H.
 \end{cases}
$$
`reads_adjoint` uses representatives in the transfer relation and
compares their ambient representative with any fixed representative of
$c$. Away from the exceptional places the matching formula gives
$\iota(A_{H,\chi}(g_v))$ as the adjoint coordinate of that representative.
Thus any other realization $(J,\psi)$ over $c$ gives the same value
almost everywhere. Injectivity of $\iota$ gives equality in $K$, so
the argument requires no continuity of $\iota$.

The subgroup $H$ has index two, hence is normal. On $H$, conjugation
from within $H$ preserves the character by multiplicativity and conjugation
from outside inverts it. The trace is therefore invariant under all
conjugations. The fixing subgroup is open and closed in the Krull topology.
Continuity of the character into the units gives continuity of both the
value and the inverse value, hence of the trace across the two clopen
sets. In `trace_eq` the Library theorem
`dense_conjugates_globalGeometricFrobenius_degreeOne` gives a dense set
of conjugates after excluding the exceptional finite set. The equality
of continuous traces extends to the whole group because $K$ is Hausdorff.

## Recovering the data

In `rootSum_eq`, equality of $1+x+x^{-1}$ and $1+y+y^{-1}$ gives
$(x-y)(x-y^{-1})=0$ by multiplication by $x$. In particular trace
$-1$ on $H$ forces the character value $-1$, by taking $y=-1$.

If $b\in H\setminus J$, the common trace on $H\setminus J$ forces
$\chi=-1$ there. For $a\in H\cap J$, both $b$ and $ab$ lie in that
difference, so multiplicativity gives $\chi(a)=1$. The extension by
one off $H$ would now be self-inverse. Therefore $H\subseteq J$, and
the common index two gives equality. The infinite Galois correspondence
recovers the field, so injectivity on active data recovers the datum.

On this subgroup the two characters are pointwise equal or inverse.
If $\psi(b)\ne\chi(b)$ then $b$ belongs to the subgroup since both
functions equal one off it. Thus $\psi(b)=\chi(b)^{-1}$. At each $a$
in the subgroup with $\psi(a)=\chi(a)$, equality at $ab$ would
contradict the choice of $b$.
The inverse equality at $ab$ gives $\psi(a)=\chi(a)^{-1}$ by cancellation.
Thus either the functions are equal everywhere or one is the inverse of
the other.

## Support of the class forms

Now assume that each active class $a$ above $c$ for which $T_d(h,a)\ne 0$
for some test $h$ admits a character satisfying `CharacterOn` and `Reads`.
At $e$, applying `reads_unique` to this character identifies $a$ with the
first or second class of the pair. At any other active datum a nonzero
value would force $d=e$, a contradiction. This gives `Pair.SoleFibre`
for $T$ and allows either or both of the two remaining forms to vanish.
