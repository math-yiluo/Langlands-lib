# Twisted coefficients on an intermediate center

`TwistedRootRestrictionStatement` is a conditional version of the
coefficient calculation in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.7 (9)–(11), pp. 202–203. It uses
the signed basis expression of II.3.2, pp. 281–282, for the specialization
step. The field is nonarchimedean local of characteristic zero.

## Two paths of restriction

Write $\gamma=u\eta$ and take the induced unipotent orbit in $L_\eta$.
`CentralizerRootData` describes the following inputs for this situation.
Take compatible lists of positive roots and the square

$$
\begin{array}{ccc}
B &\xrightarrow{p}& A\\
\downarrow s &&\downarrow r\\
\Omega &\xrightarrow{q}&\Omega'.
\end{array}
$$

Here $B,A$ index roots of $A_{M_\eta},A_{L_\eta}$ in $G_\eta$ with
nonzero restriction to $A_{\tilde L}$. The bottom lists are for
$A_{\tilde M},A_{\tilde L}$. A zero vector in the latter list can serve
as the image of roots killed by restriction. The two paths agree both on
labels and on vectors. For the latter, the ordinary spaces are $W,V$,
the twisted vectors live in $E$, and the maps satisfy
$P_U\mu=\nu\pi$ with $\pi:W\to V$, $\mu:W\to E$, $\nu:V\to E$.
Here $P_U$ projects orthogonally to $U=(D.\mathrm{relative}\ L)^\perp$
for the Levi spaces $D$ of the statement.

The upper row carries the hypotheses of
[induction at each ordinary root](RootCoefficientInduction.md), including
the two expansions and the comparisons of orders in the subgroups for
integral multiples. The lower row carries the two definitions of the
twisted vectors from II.1.5, p. 194, written for nonzero final restrictions
as

$$
c_i x_i=\sum_{s(b)=i}\mu\rho_b,\qquad
d_j y_j=\sum_{r(a)=j}\nu\sigma_a .
$$

Thus all ordinary roots contributing to these two formulas are retained.
Identifying the root lists, the projections and the two orbit expansions
for actual groups is a geometric input.

## Specialization

Assume $P_U x_i=y_{q(i)}$. Substitution of II.1.4 (4), p. 193, into
the second formula and regrouping by the square gives II.1.7 (11),

$$
d_j y_j=\sum_{q(i)=j}P_U(c_i x_i).
$$

For $y_j=0$ both sides vanish by projection alone. This is the vector
identity used by `WeightedDescent.RestrictedBases.rho` in
[UnitRealization](UnitRealization.md).

Take $L\le R$ and the flat condition `HasFlats D L R x` of
[BasisRestriction](BasisRestriction.md). At points $a_0,b$ assume that
the characters agree along each nonzero projection and that the common
value differs from its inverse. In the application $a_0$ is the image of
$b$ on the larger torus. For all $a$ in a neighborhood of $a_0$, the
sum of the signed coefficients on the original flats, with factors
$D.d\ R\ L\ B$, equals the signed coefficient on
$D.\mathrm{relative}\ R\cap U$ at $b$. Both coefficients are written as
`onFlat` with logarithmic weights. Indeed, in the projected moment only
tuples with independent projected vectors contribute. All their logarithms
are locally constant, so the equality at $a_0$ suffices. This gives the
coefficient limit of (9) with these inputs. The statement concerns the
coefficients alone and leaves the orbital integrals separate.
