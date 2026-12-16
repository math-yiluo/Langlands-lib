# Counting orbits for the Whittaker sign

`Langlands.Endoscopy.Real.whittakerSignFormula` proves
[`WhittakerSignStatement`](WhittakerSignStatement.md). For an action
$\sigma$ on a finite set $X$, the sign at $a$ is $(-1)^{|X|-r}$, where
$r$ counts the orbits of the single permutation $s=\sigma(a)$. In the
`OddHeightD n` model, the generator acts with sign $(-1)^{\lfloor n/2\rfloor}$.

## Counting all cycles

Mathlib's `cycleType` records only cycles of length greater than one.
Write $S$ for the sum of its entries and $C$ for their number.
To include the singleton orbits, `rootOrbitCount_eq` maps $X$ onto the
disjoint sum of `Function.fixedPoints s` and `s.cycleFactorsFinset`.
A fixed point maps to itself in the first summand. A moved point $x$
maps to `s.cycleOf x` in the second. Every cycle factor occurs by taking
any point of its nonempty support, using `Equiv.Perm.cycle_is_cycleOf`.

Two points have the same label exactly when `s.SameCycle` relates them.
Indeed, the orbit of a fixed point is a singleton, and on the support
this equivalence is `Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support`.
Thus `Setoid.quotientKerEquivOfSurjective` identifies the orbit quotient
with the disjoint sum. By `Equiv.Perm.card_fixedPoints` the first summand
has size $|X|-S$. The second has size $C$, since `cycleType` maps each
factor to its support size. Hence

$$
r=|X|-S+C,\qquad |X|-r=S-C.
$$

The bounds $S\le |X|$ and $r\le |X|$ follow from `sum_cycleType_le` and
surjectivity of the quotient map. They ensure the subtractions in the
calculation are exact in the natural numbers. `sign_eq_orbit_drop` uses
`Equiv.Perm.sign_of_cycleType`, which gives exponent $S+C$ in the integer
units. After casting to $\mathbb C$, the sign is unchanged when the
exponent decreases by $2C$, giving the asserted formula.

## The final coordinate

The flip changes the Boolean precisely at roots $(i,j,b)$ with $j+1=n$.
In zero-based indices, `card_flip_support` gives a bijection from
`Fin (n / 2) × Bool` to this support by

$$
(k,b)\longmapsto (n-(2k+2),\ n-1,\ b).
$$

The bound $k<\lfloor n/2\rfloor$ ensures that the indices are valid and
that the distance is $2k+1$. The first index determines $k$, and the
Boolean is preserved. Conversely the odd distance $j-i$ gives the
preimage with $k=\lfloor(j-i)/2\rfloor$. For $n=0,1$ both sets are empty.

The flip squares to the identity, so `Equiv.Perm.cycleType_of_pow_prime_eq_one`
with prime $2$ gives $S=2C$. Since `sum_cycleType` identifies $S$ with
the support size $2\lfloor n/2\rfloor$, the drop $S-C$ is
$\lfloor n/2\rfloor$. Applying the general formula to `evenRootAction n`
at `ofAdd 1` gives the sign.

This is the finite calculation in the argument of Kaletha–Mezo, §4.6,
Lemma 4.6.2, pp. 27–28, with the normalization after Lemma 5.2.5, p. 36
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The coordinate model concerns the even orthogonal action of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–196
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Identifying the model with roots of a real group and comparing its orbit
count with the group's $q$-invariant are separate steps.
