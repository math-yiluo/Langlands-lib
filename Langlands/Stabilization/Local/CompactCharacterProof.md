# Proof of the compact character identities

`Langlands.Stabilization.Local.Chamber.InducingFamily.compactCharacter`
proves the full [`CompactCharacterStatement`](CompactCharacter.md) for every
inducing family `D`. The source is Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.1.3, printed pp. 938–941 (PDF
pp. 378–381): the definition (1) of ${}^cJ$ on p. 939, the proof of
Proposition (i) on pp. 940–941 (the sum in $X$ is finite and the integrals do
not depend on the points $\nu_{\tilde S}$), the invariance under conjugation
on p. 941 (the term indexed by $X$ and $\tilde S$ equals the term indexed by
$\mathrm{ad}_x(X)$ and $\mathrm{ad}_x(\tilde S)$), and the change of
variables on p. 941 showing that $\mu\mapsto{}^cJ(\mathrm{Ind}(\tilde\pi_\mu),f)$
is a finite sum of exponentials $e^{\langle\mu,X\rangle}$. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

Linearity of ${}^cJ$ in the test is implicit in the source; here it is
proved from the integrability of the coefficients on the contour. The
analytic inputs are imported results:

* `chamberInversion` (proof of `ChamberInversionStatement`, module
  `Langlands.Stabilization.Local.ChamberInversionProof`): finiteness of the
  set of heights with a nonzero summand, and equality of the summands for
  two families of deep shifts with the same directions;
* `chamberTranslation` and `summand_twist` (module
  `Langlands.Stabilization.Local.ChamberTranslationProof`): an imaginary
  twist $\mu$ multiplies the summand at height $x$ by `phase x μ`, and the
  chamber sum has a finite expansion uniform in $\mu$;
* `ClearsAt.integrable` (module
  `Langlands.Stabilization.Local.ChamberDescentProof`): every coefficient is
  integrable on a contour at a deep shift;
* `DeepShift.nonzero` (module
  `Langlands.Stabilization.Local.ShiftedCoefficientProof`): the common
  denominator does not vanish on such a contour.

All of them are applied at the affine origin, height $0$, where the family
supplies `D.rational f : ClearsAt (D.J f) 0 (denominator D.poles)`.

## Deep shifts and finiteness

The private lemma `move` is the third assertion. Fix a test $f$, a twist
$\mu$ and shifts $\nu$ that are deep for the directions `D.w`. The third part
of `chamberInversion`, applied to $J(f)$ with the shift families `D.ν` and
$\nu$, gives two facts about the untwisted summands $A_{x,P}$: the heights
$x$ with $A_{x,P}\neq0$ at `D.ν` for some chamber $P$ form a finite set, and
the summand functions at `D.ν` and at $\nu$ are equal. By `summand_twist`
the twisted summand at $\nu$ is `phase x μ` times $A_{x,P}$ at $\nu$, hence
times $A_{x,P}$ at `D.ν`. A nonzero twisted summand therefore forces a
nonzero untwisted one, so the twisted support lies in the finite set. The
same rewriting, applied inside `chamberSum`, shows that `compactJ f μ`,
which is defined with `D.ν`, equals the chamber sum with $\nu$.

The private lemma `support` takes $\nu=$ `D.ν`: the lattice function
$x\mapsto\sum_P(\text{twisted summand})$ vanishes outside the same finite
set.

## Linearity in the test

For additivity (`additive`), the two lattice functions of $f$ and $g$ have
finite support, so `finsum_add_distrib` splits the outer sum, and the finite
sum over chambers splits termwise. After `summand_twist` it remains to treat
one untwisted summand. The coefficient divides the value on the section at
the origin by a monomial, and `D.J` is additive, so the coefficient of
$J(f+g)$ at $x$ is the sum of the coefficients of $J(f)$ and $J(g)$ at every
point. Both coefficient functions on the contour at `D.ν P` are integrable by
`ClearsAt.integrable` (with `D.full` and `D.deep P`), so the integral is
additive, and the weight and the phase distribute over the sum.

For homogeneity (`homogeneous`), `mul_finsum` and `Finset.mul_sum` move the
scalar $c$ inside both sums; no finiteness is needed for this step. Then
`D.J (c • f) = c • D.J f`, the scalar passes through the coefficient and
`integral_const_mul` pulls it out of the integral.

These two lemmas give the complex linear map whose value at $f$ is the
function `D.compactJ f` of the twist; this is the first assertion.

## Finite expansion in the twist

The third part of `chamberTranslation`, applied to $J(f)$ with the poles,
the directions `D.w`, the shifts `D.ν` and height $0$, supplies one finite
set $S$ of heights such that for every $\mu$
$$
\mathrm{compactJ}(f,\mu)=\sum_{x\in S}\mathrm{phase}_x(\mu)\sum_P A_{x,P}.
$$
With the coefficients $c_x=\sum_P A_{x,P}$ this is `D.Polynomial`, the second
assertion. It is the identity of p. 941 with `phase x μ` in place of
$e^{\langle\mu,X\rangle}$; the set $S$ is defined from the untwisted summands
and does not depend on $\mu$.

## Vanishing

Assume that $J(f)$ vanishes on the section at the origin wherever the
denominator is nonzero (`vanish`). For every chamber $P$ and every point
$t$ of the imaginary torus the denominator is nonzero at
`contour (D.ν P) t` by `DeepShift.nonzero` applied to `D.deep P`. Hence the
coefficient of $J(f)$ vanishes along the whole contour, every untwisted
summand is $0$, and by `summand_twist` so is every twisted summand. The
chamber sum of zeros is $0$ for every $\mu$, which is the fourth assertion.

## Change of presentation

`Relabels.equal` proves the last assertion. A relabelling consists of a
bijection $e$ of the lattices, a bijection $q$ of the chambers and a
measure-preserving measurable equivalence $j$ of the imaginary tori, with
`D.ω P x = D'.ω (q P) (e x)`, and with the coefficient at $x$ of the
$\mu$-twist of $J(f)$ on the contour at `D.ν P` and the point $t$ equal to
the coefficient at $e(x)$ of the $\mu'$-twist of $J'(f)$ on the contour at
`D'.ν (q P)` and the point $j(t)$, for every test $f$.
The lattice `finsum` is reindexed along $e$ (`finsum_eq_of_bijective`, valid
without any finiteness), the sum over chambers along $q$
(`Fintype.sum_equiv`), the weights are rewritten, and the integral over the
first torus is transported to the second by
`MeasurePreserving.integral_comp'`, after which the integrands agree. This is
the termwise identification by which the source proves that (1) depends
only on the induced representation.
