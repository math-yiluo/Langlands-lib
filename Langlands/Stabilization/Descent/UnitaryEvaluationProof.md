# The identity summand on the descended unitary test

[`unitaryEvaluation`](UnitaryEvaluationProof.lean) proves
[`UnitaryEvaluationStatement`](UnitaryEvaluation.md) in the rational
$SU(3,1)$ chart. Write $O_1$ for the ordinary class of the identity, $X$
for `T.parameter p`, $d$ for the base representative and

$$
 a=\texttt{Z.unipotent d (Z.f d)}.
$$

By [the definition of `Cover.unipotent`](DescentCover.md), this is the
invariant distribution at the parameter of `Z.point d`, evaluated on the
supplied test. The point has value one by `Z.one`. The group and twist in
`AtBase` identify the setting as the connected centralizer with identity
twist. The calculation keeps the entire unipotent distribution.

The formulas specialized here are those of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.2.3(7), p. 626,
VII.8.3(1) and VII.8.4(3)–(7), pp. 919–921, and VII.1.9, pp. 767–768
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## The representative and the two counts

For each $z\in R$, `AtBase.label` and `AtBase.fibre` place the transporter
in the fibre of `L.label z`. Uniqueness in
[`unitaryCoefficient`](UnitaryCoefficientProof.md) makes equality of this
label with $O_1$ equivalent to membership in the fibre of $O_1$. The same
theorem identifies this membership with rational return. The geometric
stable and full centralizers coincide by `Chart.geomStable_eq_full`, so
[`Chart.returns_iff_doubleClass`](UnitaryRationalFibreProof.md) identifies
return with equality of double classes with the base. The base is represented
by $d$, and the double class map is injective on $R$. Thus

$$
 L.\mathrm{label}(z)=O_1 \quad\Longleftrightarrow\quad z=d.
$$

In particular the selected fibre $E$ has exactly one element.

[`unitaryEllipticity`](UnitaryEllipticityProof.md) gives the connected
Weyl order four and the singleton chamber stabilizer for the positive
readout. `transport_counts` first identifies the coordinate systems and
then the pairs and chambers. This gives $|\texttt{Z.Weyl}|=4$ and
$n=|\texttt{Z.chambers.fix Z.p}|=1$.

## The rational indices and the two evaluations

At $d$, [`descentFixed`](DescentFixedProof.md) with
[`descentComponents`](DescentComponentsProof.md) gives the product of the
cardinality of the component diagram's double class fibre with its rational
index. That product is $n=1$, so the rational index is one. This argument
does not require identifying the diagram's fibre with $E$.

Put $m=Y.m(d)$. The equivalence in `AtBase.volume` takes $m.I$ to the
stable rational points and detects $m.G$ by membership in the image of the
connected rational points. By [`Chart.neutralPoints_eq_full` and
`Chart.stablePoints_eq_full`](UnitaryCentralizerProof.md) these two subgroups
of the ambient rational group both equal the full rational centralizer.
Hence $m.G=m.I$ and $m.G$ has index one. Injectivity of `L.i d` makes the
index of the image of $m.G$ the product of this index and the index of the
range of `L.i d`. By `AtBase.stable` the second factor is precisely the
rational index computed above.

For every auxiliary set $W$, the character is trivial. The numerical
right side of VI.2.3(7) in the descended form on p. 920 therefore equals
$a$, since the full image index is one. In VII.8.3(1) the contribution
uses the index of $m.G$ in $m.I$. Summing just over $E$ retains its term at
$d$, and the normalizing factor $n^{-1}$ is one. This gives the normalized
subsum for $O_1$ in the regrouping of VII.8.4.

## Volume and coefficient comparisons

The volume calculation uses `Z.Comparison W d` separately. Put
$b=\tau(m)\operatorname{covol}(m.\mathrm{lattice},m.\mu)^{-1}$.
Since $m.G$ has index one, `Volume.mass` is $b$. The comparison gives
`Z.average W d` as $b^{-1}$ times `Z.unipotent d`. The lattice covolume
is nonzero, so for $\tau(m)\ne 0$ the product on the test is
$b(b^{-1}a)=a$.

Finally, for an original test $f$, choose one $W$ from the eventual
hypothesis `L.Formula D f W d`. Substitution of the label and the numerical
evaluation gives $D.\mathrm{coeff}(O_1)(f)=a$. Under
`D.RationalLocalization`, evaluate the distribution identity of
`unitaryCoefficient` on $f$ and substitute this equality to obtain

$$
 D.\mathrm{invariant}(X)(f)=a+
 \left(\sum_{O\in T.\mathrm{others}(p)}D.\mathrm{coeff}(O)\right)(f).
$$

Only the ordinary identity class is removed. The relation between the
original and descended tests in VI.2.3(7) remains an input through `Formula`.
