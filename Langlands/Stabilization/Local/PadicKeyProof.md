# Inversion for the Levi family and the first reduction in X.3.5

`PadicKey.padicKey` proves [PadicKey.Statement](PadicKey.md) over a
nonarchimedean local field of characteristic zero. The three parts explain
why the choice of auxiliary lift preserves the multiplier equation, how the
chosen Levi transfers detect zero, and when a test gives equality of the
ordinary and endoscopic weighted integrals.

## Covariance

Fix a test $f$ in `tests00` and a scalar $a$. Write $x=\epsilon(f)$ for
the almost compact class and $y$ for the compact Levi constant term.
By [`almostAuxiliaryRestriction`](AlmostAuxiliaryProof.md) a single compact
class $z$ gives the values of $x$ at the two rows being compared, even
when the auxiliary spaces differ. Thus `covariance` can compare the equations
$B_p(z)=a B_p(y)$ for the compact auxiliary sums $B_p$. Under a central
translation by $c$ up to geometric conjugacy, both sides acquire the unit
$\chi(c)^{-1}$, which cancels. For paired lifts under a normalized change
of auxiliary data, [`auxiliaryCovariance`](AuxiliarySumProof.md) gives
the equivalence of the two equations directly.

## Inversion

First let $z$ be compact with vanishing auxiliary sums for the family
$E$ of `LeviTransfers`. For each datum $e$ and row $p$, `transfer_zero`
lifts $z$ to a test representative. The matching identity `matchesTests`,
`row_apply` and `auxiliarySum_classOf` give
$$
  \operatorname{ev}_{p}(T_e z)=d_e^{1/2} B_{e,p}(z)=0,
$$
where $T_e$ is the given transfer of tests. The square root of the absolute
value of the twist determinant occurs in the transfer identity, outside
the sum in X.3.5 (1). By `LocalMatching.determines` under `DescentLaws`,
these evaluations force $T_e z=0$ in the stable quotient.

Every normalized source orbital evaluation $I_i$ belongs to `sourceGeom`.
Indeed, if a test vanishes on the rational twisted orbit of $i$, its
weighted integrand on the quotient vanishes at every coset, as one sees
by choosing a representative (`eval_geom`). The image condition `E.image`
therefore writes $I_i$ as a finite sum of transfers of stable geometric
distributions $D_e$. Evaluating on $z$ gives
$$
  I_i(z)=\sum_e D_e(T_e z)=0
$$
by `sum_zero`. Since source orbital evaluations separate classes by
`orbitalQuotient`, this proves `compact_zero` for the chosen family.

For an almost compact class $x$, each row has a height $h$ such that
its value on the compact slice at $b$ equals its value on $x$ times
$1_{b=h}$. This is the slice formula in `almostAuxiliaryRestriction`.
If every row vanishes on $x$, `compact_zero` thus applies at every height.
Evaluating the slice at the height of $i$ recovers the almost compact
orbital evaluation at $i$. A second application of `orbitalQuotient`
gives $x=0$. The converse follows by linearity, completing `inversion`.

## Vanishing criterion

For $f$ in `tests00`, `Realizes` identifies the regular values of
$\epsilon(f)$ with the endoscopic integral minus the ordinary integral.
If the two integrals agree, the zero class has the required regular values,
so uniqueness gives $\epsilon(f)=0$. Conversely, evaluating the zero class
gives agreement. By `inversion` and the equation in `Multiplies`, the
condition is equivalent to
$$
  s_e(\delta) B_{e,p}(y)=0
$$
for every $e$ and every lift $p$ of $\delta$. Over $\mathbb C$ this says
exactly that the transferred constant term vanishes wherever the multiplier
is nonzero. Thus `reduction` gives agreement throughout `tests00` if all
multipliers vanish. For $X=\varnothing$ the intersection defining `tests00`
is the whole invariant quotient. The existence and vanishing of the
multipliers and the removal of a nonempty exceptional restriction are
separate questions.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2 (2016), X.3.5, equation (1) and key hypothesis 1 on p. 1164,
first reduction on p. 1165, `moeglin-waldspurger-2016-twisted-stabilization-2`,
PDF SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
