# Testing local logarithmic tensors on a common power chart

`localCoefficient` proves `LocalCoefficientStatement`. For a nonarchimedean
local field $F$ of characteristic zero and $N>0$, it identifies the source
and stable distribution fibres and transports every ambient tensor to
`ChartValue`. One automorphism $g$ of germs works for every lattice $J$.
For any ambient tensor $x$ and test $f$, the transport $u_J$ satisfies

$$
 \operatorname{test}(u_J x,f)=g(\operatorname{test}(x,f)),
 \qquad g([h])=[a\mapsto h(a^N)].
$$

Here both test values are viewed in the space of complex germs at one.

## Source and scope

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.3.3–4, printed pp. 282–285, use logarithmic products for scaled
roots and take coefficients modulo the annihilator of induction. II.3.8,
pp. 292–294, places the endoscopic coefficient in the tensor product of
$U_J$ with this distribution quotient. III.7.1, pp. 393–399, works over a
single stable semisimple class on the primed side and explains the common
argument of the germs after formula (3) on p. 394. The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

The power map clears denominators within the source split coordinates.
The pullback along the endoscopic map $\xi$ of II.3.8 is separate data in
`LocalPull`. The theorem takes the local row, including its transfer squares
and smaller stable coefficients, as input. The comparison of the endoscopic
and ordinary coefficients requires further arguments.

## The two fibres

Apply the source clause of `sourceFibre` with the finite set `Z.S`.
The Jordan parameter, orbit representatives and support condition supplied
by `Z` give `sourceOver M O = geometricAt M.tests Z.p`. The right side
consists of forms annihilating tests whose regular evaluations vanish near
all the prescribed parameter values.

For `D.over c`, apply the stable clause with the singleton $\{c\}$ and
`D.reps c`. On semisimple elements the support condition reduces to
`D.Q.value s = c`. The filter and rows in `P.transfer` are exactly
`primedFilter D c` and `diagonalRows e.Y.tests`. The diagonal coefficients
are one because the test space already uses stable evaluations.

## Normalization and transport

Write $m/N$ for a rational root with numerator $m$. Near one, evaluating
$m/N$ at $a^N$ gives the integral character $m$ at $a$. The logarithmic
factor is $\log |z-z^{-1}|_F$ with the residue-normalized absolute value.
`atOne` allows Haar-null exceptions near one. The proof applies
`rationalSpaceLaws` once to obtain $g$ and the image equality for every
$J$. It then restricts $g$ to `rationalU F N H.S H.n J` and uses
`LinearEquiv.ofEq` to identify the image with `U F H.S H.n J`.

Fix Haar measures as in II.3.1–2, p. 279. Both `orbitalTest` and
`CentralChart.restriction` pair a distribution $d$ with the same constant
term $r f$, where $r$ is `L.constant laws` in the measures of `SourceLevi`.
The reverse of the source fibre equality therefore identifies the two
quotients by $\{d\mid \forall f,\ d(r f)=0\}$. `changeFibre` tensors the
restricted germ equivalence with this identification. On a pure tensor
$v\otimes[d]$ testing gives $d(r f)\,v$, so transport introduces no
measure factor. The testing clause of `sourceFibre` gives the identity
for every tensor. Applying `Subtype.val` to both sides yields the displayed
equality of underlying germs.
