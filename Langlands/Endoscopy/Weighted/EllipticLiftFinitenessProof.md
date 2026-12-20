# Finiteness of elliptic lifts in the full parameter coset

`Langlands.Endoscopy.Weighted.ellipticLiftFiniteness` proves
[`EllipticLiftFinitenessStatement`](EllipticLiftFiniteness.md) for every based datum
$D$ and group $\Gamma$ in the statement. The hypotheses are a placed induction with
standard Levi presentations, either twisted or ordinary, and `LiftRootEquations`.
The counting argument concerns the elliptic indices in J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.2, p. 158 and §6.3, pp. 161–163,
especially condition (9) (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
It deduces finiteness from the given orbit equations. Establishing those equations
for a particular induction is a separate question.

## Representatives

Write $F_M,F_G,C,Q_q$ for `X.fixedM`, `X.fixedG`, `X.M'` and `X.induced q`.
For every class $q$ of $s F_M$ modulo $F_G$, `lift_representative` chooses a
representative $s z_q$ with $z_q\in F_M\cap C$. In the twisted case
`leviCenterProduct` gives $F_M=F_G F_M^0$, and `ellipticLiftCenters` gives
$F_M^0=C^0$. Dropping the $F_G$ factor preserves the class. In the ordinary
case `ellipticLiftCenters` gives $F_M\le C$ directly. This step applies also to
nonelliptic classes.

## Finitely many possible records

For an ambient coroot $y=\alpha^\vee$, let $n$ be its given positive period and
$N y$ the sum of its first $n$ translates starting with $y$. Since $z_q$ is fixed
by the twist, evaluation at $z_q$ is unchanged by the inverse coweight map
`diagramTwist`. Induction over the translates and then over the sum gives
$z_q(N y)=z_q(y)^n$ in `eval_diagramNorm`.

`LiftRootEquations.record` keeps $z_q(y)$ if it satisfies

$$
z_q(y)^{2n}=\bigl(s(N y)^2\bigr)^{-1}
$$

and stores `none` otherwise. The solutions embed in `Polynomial.nthRootsFinset`
over $\mathbb C$ since $2n>0$. The record therefore takes values in a finite
product of finite types. For each coroot of the induced group at $q$,
`restriction` supplies an ambient coroot restricting to it with
$((s z_q)(N y))^2=1$. Expanding the square gives the displayed equation, so
`recorded_coroot` ensures that its value is kept. Only this direction of the
root criterion is needed. The sum calculation works for any length and does
not need a separate use of `returns`.

## Finiteness within a record

Fix an elliptic class $q$ and let $p$ have the same record. Then $t=z_p/z_q$
lies in $C$. The placed groups `P.M'` and `P.Gs q` have the same torus in either
branch. Lift $t$ to a point of the latter torus. Each induced coroot evaluates
there to $1$, because on the ambient coroot supplied above the two recorded
values coincide. Thus $t$ belongs to the full centre of `P.Gs q`. Applying
`PlacedDual.center_inf_fixed` to `inducedLevi` and `agreement` now puts $t$ in
$Q_q$. This is `div_mem_induced`.

Ellipticity gives finite index of $Q_q\cap X.G$ in $Q_q$. In the twisted case
`inducedCenterIntersections` gives
$X.G\cap Q_q=X.G\cap C=F_G\cap (\widehat T^{\widehat\theta})^0\le F_G$.
In the ordinary case $X.G=F_G$. Hence `fixed_relIndex` gives finiteness of
$Q_q/(Q_q\cap F_G)$ in both cases.

`finite_of_translate` sends $p$ in the fibre to the class of
$(s z_p)/(s z_q)$ in this finite quotient. Equality of two images says that
their representatives differ by an element of $F_G$, so the original classes
are equal. Finally `finite_by_fibres` decomposes the elliptic subtype into the
sum of the fibres of the record map. Each nonempty fibre is finite by this
injection, and the finite set of records suffices even if there are no elliptic
classes.
