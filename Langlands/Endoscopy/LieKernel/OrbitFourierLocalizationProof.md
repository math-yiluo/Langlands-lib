# Fourier localization along regular orbits

`OrbitPhase.orbitFourierLocalization` proves `OrbitFourierLocalizationStatement`.
The argument uses the cancellation principle for Fourier orbital integrals
in Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups* (notes by DeBacker and Sally, 1999), Lemma 7.1. The uniform rate here
comes from the polynomial estimate in `OrbitPhaseEstimate` and the explicit
error bounds in `OrbitPhaseShift`.

Fix compact sets $Y,L$. Use the coordinate norm from `finiteCoordinates`.
Take $C\ge1$ and $m$ from `commutator_bound`, and $\varepsilon>0$ and
$A\ge1$ from `phase_shift`. For a regular $z\in L$, put

$$
 d=\min(1,\|D(z)\|^m),\qquad r=d/C.
$$

Then $0<r\le1$. Given a neighborhood $V$ of $z$, use `exists_test_average`
with radius $\varepsilon r$. It gives a unit mass test $f$ supported in $V$
and a test $h$ with integral of the norm at most one. The test $h$ is
invariant under isometric conjugations moving $z$ by at most $\varepsilon r$.
Its support lies in the closed ball of that radius about $z$ and consists
of regular points with the same discriminant factor as $z$. The Fourier
orbital integrals of $f$ and $h$
agree at every regular point.

Take $w=g^{-1}\cdot y$ with $y\in Y$. The commutator estimate implies
$r\|w\|\le1+\|[z,w]\|$. If $r^2\|w\|>A$, `phase_shift` supplies a
conjugation in the averaging group whose change of character is constant and
nontrivial on the entire support of $h$. By `hat_zero`, $\widehat h(w)=0$.
Consequently every frequency under consideration with nonzero transform
satisfies $d^2\|w\|\le AC^2$.

Take the fixed compact set to be the inverse coordinate image of the closed
ball of radius $AC^2$ at zero. If $\|D(z)\|^m\ge1$, take the unit $a=1$.
Otherwise take $a=(D(z)^{2m})^{-1}$. In both cases $\|a^{-1}\|=d^2$, so
$a^{-1}w$ belongs to that compact set. For the residue-normalized absolute
value, $\log|a|$ is either zero or $2m(-\log|D(z)|)$. Thus the required bound
holds with $c=1+2m$ and exponent one. Only multiplicativity is used for this
last computation, independently of the normalization of the coordinate norm.
