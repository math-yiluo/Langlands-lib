# Proof of the change of lift in a generic realization

The theorem `Langlands.Endoscopy.Tempered.shiftedRealization` proves
[`ShiftedRealizationStatement`](ShiftedRealizationStatement.md) for every
residual involution $\epsilon_0$, word $z$, inducing class $c$ and generic
realization $Z$. The proof is a direct change of representative calculation in
the generic intertwining model. It has two parts: three private lemmas about an
arbitrary pair of lifts $x,y$ of a parabolic $D$ (the section `Comparison`), and
the specialization to the generic realization.

Throughout, $G$ is a nonarchimedean group, $D=(P,M,N)$ a parabolic of the
generic model, $\tau$ a representation of $M$, and $x,y$ two lifts of $D$ to
itself with $\tilde y=m\tilde x$ for some $m\in M$. For a lift $w$,
$w\tau=\tau\circ\mathrm{Int}(\tilde w)^{-1}$ is `Lift.act`, and
`Lift.normalizedOperator` is
$N_w(f)(g)=\kappa\,(R(f))(\tilde w^{-1}g)$, where $R$ is the member of a
same-Levi family from $D$ to the pullback parabolic
$\tilde w^{-1}D\tilde w$ (`Lift.pullback`).

## The pullback parabolic is unchanged

The private theorem `samePullback` shows $y$ and $x$ have the same pullback.
By `Lift.transports_pullback`, an element $g$ lies in the pullback parabolic
of $y$ exactly when $\tilde y g\tilde y^{-1}\in P$, and similarly for the
radical with $N$. Since $m\in M\subseteq P$, the element $m$ normalizes $P$
(`Subgroup.le_normalizer`) and $N$ (`split.le_normalizer`), so
$\tilde y g\tilde y^{-1}=m(\tilde x g\tilde x^{-1})m^{-1}$ lies in $P$ (resp.
$N$) if and only if $\tilde x g\tilde x^{-1}$ does. The two Levi parabolics
then have equal parabolic and radical subgroups and the same Levi $M$; the
remaining fields are proofs, so the two structures are equal.

## The shifted extension

The private definition `newExtension` turns an equivalence
$E:x\tau\to\tau$ into the equivalence $\tau(m)\circ E:y\tau\to\tau$. The map
$\tau(m)$ is a linear equivalence with inverse $\tau(m^{-1})$. For $n\in M$
the inverse action of $y$ satisfies
$\tilde y^{-1}n\tilde y=\tilde x^{-1}(m^{-1}nm)\tilde x$, so
$(y\tau)(n)=(x\tau)(m^{-1}nm)$. The intertwining property of $E$ then gives
$$
\tau(m)\,E\,(y\tau)(n)=\tau(m)\,\tau(m^{-1}nm)\,E=\tau(n)\,\tau(m)\,E .
$$

## Normalized operators and torsion

The private theorem `normalizedTranslate` shows, for one same-Levi family $F$
and one scalar $\kappa$,
$$
N_y(f)(g)=N_x(f)(m^{-1}g).
$$
Both sides unfold to $\kappa$ times the value of $F$ from $D$ to the pullback
parabolic, and the pullbacks agree by `samePullback`; then
$\tilde y^{-1}g=\tilde x^{-1}(m^{-1}g)$.

The private theorem `shiftedValue` assumes $m^2=1$. It evaluates the
self-map of `Lift.selfMap` for $y$, built from $N_y$ and $\tau(m)E$:
by `Lift.selfMap_eval` and `normalizedTranslate`, its value at $g$ is
$\tau(m)\,E\big(N_x(f)(m^{-1}g)\big)$. Since $(m^{-1})^2=1$,
`Parabolic.eval_torsion` from
`Langlands.Endoscopy.GenericIntertwining.LeftCocycleFromFactorsProof` gives
$N_x(f)(m^{-1}g)=(x\tau)(m^{-1})\,N_x(f)(g)$, because the positive half
modulus is trivial on torsion elements (`Parabolic.half_of_pow_eq_one`). The intertwining property of $E$ moves this
factor through $E$ as $\tau(m^{-1})$, which cancels $\tau(m)$. Hence the value
is $E\big(N_x(f)(g)\big)$.

## The generic realization

In `shiftedRealization` the lift $x$ is `Z.lift z.toWeyl`, the element $m$ is
`Z.model.levi (1, ε₀)` and $\tau$ is `Z.model.rep π` with
$\pi$ = `R.linear.inducing p c`. Let $E$ be the extension
`(R.op p z c).extension` of the table, an equivalence from
$\pi\circ(\text{lift action})^{-1}$ to $\pi$. By
`GenericRealization.act_levi`, $(x\tau)(\ell(a))$ agrees with the table action
at $a$, where $\ell$ is the Levi isomorphism `Z.model.levi`. Applying the
intertwining property of $E$ at $\ell^{-1}(n)$ shows that the same linear
equivalence is an equivalence $e:x\tau\to\tau$.

From $\epsilon_0^2=1$ one gets $(1,\epsilon_0)^2=1$ and so $m^2=1$, because
$\ell$ is a group isomorphism. The equivalence of the statement is
$A=$ `newExtension hu τ e`. Its underlying map is $\tau(m)\circ E$, and
`GenericModel.rep_levi` gives $\tau(m)=\pi(1,\epsilon_0)$. By the definitions
of `Operators.shifted` and `Operators.op`, the map
$\pi(1,\epsilon_0)\circ E$ is exactly `R.shifted p z.toWeyl z.s₀ ε₀ c`.

For the section identity, $T$ = `Z.model.toD (Z.model.rep_levi π)` is the
identity on functions from sections of the table's parabolic model to sections
of the generic parabolic, and `GenericModel.sections_ext` reduces the equality
to values at each $g\in G$. With $F$ = `Z.family τ` and $\kappa$ =
`Z.scalar z.toWeyl`, `shiftedValue` evaluates the left side to
$E\big(N_x(Tf)(g)\big)$. The right side $T(\texttt{R.selfMap p z c f})$
takes at $g$ the value of $E$ on the table's normalized operator
`R.normalized p z.toWeyl c f` at $g$, by the definition of
`ParabolicModel.Operator.selfMap`. The field
`GenericRealization.normalized_eq` identifies that value with $N_x(Tf)(g)$.
So the two sides agree.

The proof uses only the hypothesis $\epsilon_0^2=1$ on the involution. It
imposes no determinant sign, Whittaker normalization or functional equation,
and $\epsilon_0=1$ is allowed.
