# The unipotent term at the rational unitary identity

`UnitaryEvaluationStatement` specializes the last rational sum of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.3–4, pp. 919–921, especially VII.8.4(3)–(4). It compares the summand
with VI.2.3(7), p. 626, and locates it in VII.1.9, pp. 767–768. The unitary
specialization is derived here.

## The descent data

Use the positive readout of the rational identity by the transporter with
matrix `g C.a`. Its two product coordinates are $(-1,1)$. `Alignment`
relates the ordinary and stable labels to the coefficient system. Write
$O_1$ for `T.ordinary (unitaryPoint C)` and $X$ for `T.parameter p`.
`AtBase` uses a representative family containing the base transporter
$d$ of the actual global inclusion. Here $d$ indexes a representative,
whereas `UnitaryOrbit.d` is the diagonal matrix in the pinned chart.
The pair and chambers of the cover are required to agree after identifying
the coordinate systems. Its rational labels must describe the endpoint
fibres of `Alignment`.

At $d$ the geometric centralizer maps onto the full twisted centralizer,
and the inclusion `L.i d` identifies the intermediate group with the
rational part of the stable subgroup there. `Chart.atIdentity` identifies
the volume groups with the stable points and the image of the connected
rational points. The descended input uses the identity component of the
centralizer and the identity twist. The character of the family is trivial.
These are compatibility hypotheses on supplied descent data.

## Two indices and one class

Set $a=\texttt{Z.unipotent d (Z.f d)}$. By the definition in `DescentCover`
this evaluates the invariant distribution of the identity parameter on
the descended test. It retains the entire unipotent distribution on the
connected centralizer, described in the original coordinates by $SO(P)$.

The statement gives connected Weyl order four and chamber stabilizer
order $n=1$. The latter counts the fixed components in VII.8.4(4).
There is exactly one representative labelled $O_1$, namely $d$.
The full-to-stable and stable-to-connected rational indices are both one,
as is the full index of the image under `L.i d`. Consequently the numerical
expression on the right of VI.2.3(7) and the normalized subsum

$$
 n^{-1}\sum_{z\,\colon\,L.\mathrm{label}(z)=O_1}
       \mathrm{contribution}(W,z)
$$

both equal $a$ for every auxiliary set $W$. These evaluations do not require
an identification of the abstract coefficient field `D.coeff` with the
right side of VI.2.3(7).

The preceding volume calculation is separate. `Volume.mass` uses the
normalization of VII.7.10 via `DescentUniform`. With the rational index
one it is $\tau/\operatorname{covol}$. For nonzero $\tau$ and the cover
comparison `Z.Comparison W d`, this cancels the factor in `Z.average W d`
when evaluated on `Z.f d`.

For an original test $f$, assume `DescentFinal.Rational.Formula` at $d$
for all sufficiently large $W$. This is the VI.2.3(7) input relating $f$
to the supplied descended test. The conclusion is $D.\mathrm{coeff}(O_1)(f)=a$.
Under `D.RationalLocalization` one also obtains

$$
 D.\mathrm{invariant}(X)(f)=a+
 \left(\sum_{O\,\colon\,D.\mathrm{label}(O)=X,\ O\ne O_1}
                        D.\mathrm{coeff}(O)\right)(f).
$$

The statement does not construct a transfer of $f$, prove the general
coefficient formula, or assert nonvanishing of any individual transfer.
