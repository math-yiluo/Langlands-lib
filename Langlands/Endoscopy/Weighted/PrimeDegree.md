# Extension degrees and square roots of normalized absolute values

`PrimeDescent.degree m ℓ` is $n=\ell^{2\varphi(m)}$. This choice is
derived from three requirements on the extension degree. Its prime power
form permits counting fixed points modulo $\ell$. Finite order actions
with period dividing $m$ must be unchanged. The square root of a normalized
absolute value must also descend.

For $m>0$ and each prime $\ell>m$, Euler's theorem gives $n\equiv 1\pmod m$
(`degree_modEq`). Hence $g^n=g$ whenever $g^m=1$ in a monoid (`degree_pow`).
Also $n\geq\ell$ for $m>0$. For every $q>1$ and fixed bound $r$, the
inequality $q^n>r$ therefore holds for all sufficiently large $\ell$
(`degree_large`).

For odd $\ell=2t+1$ we have $\ell^2=1+2(\ell-1)(t+1)$. Raising this
congruence modulo $2(\ell-1)$ to $\varphi(m)$ gives
$n=1+2(\ell-1)k$ for some natural number $k$ (`degree_shape`). For fixed
$q>0$ and all primes $\ell>\max(q,2)$, Fermat's theorem gives
$q^{(n-1)/2}\equiv 1\pmod\ell$ (`half_modEq`).

For a sequence of natural counts $a_\ell$ congruent to a fixed natural
number $a$ at all sufficiently large primes, `of_nat` uses the integer
multiples of $1\in\mathbb C$ as the error subgroup. For $a>0$,
`zpow_nat` extends the conclusion to every integral power by applying
`of_nat` or `PrimeDescent.inv_nat` to the nonnegative power counts.

In particular `sqrt_zpow` proves `PrimeDescent` for the complex images of
$\sqrt{(q^n)^d}$ with base value $\sqrt{q^d}$ for every integer $d$ and
$q>0$. Indeed, for odd $\ell$,

$$
  \sqrt{(q^n)^d}=\sqrt{q^d}\,(q^{(n-1)/2})^d.
$$

The last factor descends to $1$ by the preceding congruence. The proof
uses the positive real square root before embedding in $\mathbb C$.
This is the arithmetic in the formula for the half-discriminant when the
residue cardinality becomes $q^n$ and the integral exponent is unchanged,
as in the normalization of `LocalField.residueNormalizedAbsoluteValue_of_ne_zero`.
The comparison of those exponents for specific field elements is a
separate input.
