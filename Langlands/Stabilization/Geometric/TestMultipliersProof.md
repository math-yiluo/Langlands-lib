# Interpolation for distributions of finite order

`testMultipliers` proves `TestMultipliersStatement`, a local criterion
for the variation in Arthur, *A stable trace formula I*, Lemma 7.2,
p. 96. The use of powers accounts for the possibility of radial
derivatives in §1, pp. 17–18.

Multiplying a test by a function $a$ of the given algebra shrinks its
support, by monotonicity of closure (`support_act`). In each stable sum
one gets the same scalar for every lift. To see this, pass to
representatives of the centralizer quotient in the orbital integrand.
The value of $a$ there is constant by `regular`. Pull it outside the
integral and then outside the finite sum. By the characterization `null`
of the normalization, a stably null test therefore remains stably null
(`act_stablyNull`).

Fix the target part $p$ and a finite list of invariant basis elements.
For each element off $p$, choose a function equal to one on $X_p$ and
zero along that element's part. Raise it to the power given by finite
order. Multiplication by this power kills that element on all tests,
so any multiple of the power does too. Take the product $b$ of these
powers, using the factor one for each element over $p$. Then $b$ is one
on $X_p$ and kills every element of the list off $p$.

Now $1-b$ vanishes on $X_p$. Take the maximum $r$ of the exponents
required for $1-b$ by the elements over $p$, using zero elsewhere. Then
$$a=1-(1-b)^r$$
acts as the identity on evaluations over $p$ in the list. It is divisible
by $b$ by the geometric sum identity, so evaluations off $p$ still vanish.
This gives `interpolate` with one multiplier independent of the test.

Both ranges use one test $g$ for the given $p$ and $f$: in the orbital
range $g=f$, and in the elliptic range $g$ is the admissible test given
by `AdmissibleGerms`. In both cases the support of $f-g$ is disjoint from
the locus of $p$, and $g$ is stably null when $f$ is. The bounded envelope
is the support of $g$, the same for all lists. For a list, the
interpolating test is $ag$ with the multiplier $a$ of `interpolate`.

* Its support lies in that of $g$ by `support_act`. In the elliptic range
  it is therefore admissible, by monotonicity of admissibility.
* If $f$ is stably null, so are $g$ and, by `act_stablyNull`, $ag$.
* Each invariant basis element over $p$ takes the same value on $f$ and
  on $g$. It is supported on finitely many classes of its semisimple
  element (`supported`), which lies over $p$ (`liesOver`). These classes
  lie in the locus of $p$, so the element vanishes on $f-g$.
