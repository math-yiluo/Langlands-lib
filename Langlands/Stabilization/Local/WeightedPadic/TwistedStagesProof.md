# Transitivity in the twisted section model

`twistedStages` proves `TwistedStagesStatement` under its scalar and
section model hypotheses. The proof works at the three given parameters.

## Normalizing the scalar factors

For the outer chart write $r(m)$ for `root` and $a_m$ for `adU m`.
The map $k=a_m a_1^{-1}$ acts by ordinary conjugation by $i_L(m)$,
so $a_{mx}=k a_x$. Pushing the radical Haar measure $du$ forward gives
$$
  r(mx)^{-2}du=r(x)^{-2} k_*du .
$$
Apply this at $x=n$ and at $x=1$ to eliminate $k_*du$. Uniqueness
of the scale and positivity give
$r(mn)r(1)=r(m)r(n)$ in `StageNormalization.root_mul`.

With $s=0$ and $\mu=\nu$, `StageNormalization.of_roots` assumes
$r(u)=r(1)$ for $u\in U_Q$ and
$r_P(n)=r(j_Q(n))r_Q(n)$. The phase at zero is one, so the outer
ordinary factor is the multiplicative ratio $r(m)/r(1)$. Writing
$j_Q(n)=i_Q(n)j_Q(1)$ and dividing the product formula at $n$ by
that at one gives the ordinary comparison. The product formula
at one itself gives the comparison at the twisted origin.

## The equivalence on sections

Send $f$ to $x\mapsto T(f(x))(1)$. To check the covariance under $P$,
write an element of its radical as $u\,i_L(v)$ with $u\in U_L$ and
$v\in U_Q$. Apply outer covariance twice, first at $i_Q(n)$ with
radical element $u$, then at $v$. Translation in the inner model and
inner covariance supply the factor $\chi_Q(n)$. The product of the
three scalar factors is $\chi_P(n)$ by `StageNormalization`.

Evaluation at $i_L(m)x$ recovers $\chi_L(m)T(f(x))(m)$. Multiplicativity
and the value at one make $\chi_L(m)$ nonzero, so evaluation is injective.
Conversely, given a direct section $g$, set
$$
 H_x(m)=\chi_L(m)^{-1}g(i_L(m)x),\qquad f(x)=T^{-1}(H_x).
$$
The scalar product law and the inclusion $i_L(U_Q)\subset U_P$
give $Q$ covariance. Local constancy in $m$ follows from the smooth
square root of the modulus, local constancy of heights and continuity
of the embedding. For outer covariance, move a radical element to the
left through $i_L(m)$ using the two twisted conjugations at $m$ and
at one. The resulting element belongs to $U_L\subset U_P$, so it acts
trivially on the direct section. Smoothness of the given direct action
gives an open subgroup fixing the compact realization of $g$. It
preserves $H_x$ under right translation of $x$, proving local constancy
of $f$ as a section with values in the inner model.

## Twisted action

Transport the equivalence to the compact realizations. Right translation
commutes with evaluation. To compare the origins at $x$, write $x$ as
the right translate of $j_P(1)$ by $y$. The same $y$ works for
$j_L(j_Q(1))$ by `SameComposite`. Apply the twisted induction identities
in both pictures and the twisted evaluation law of the inner model.
The character at $y$ is the same on both sides. The remaining scalar
equality is exactly the origin clause of `StageNormalization`.
`Character.finiteRankIntegratedAction_equivariant` now gives the
conjugation of integrated operators after composing with the origins.

The auxiliary `realizesWithModel` packages the inner induced action as
a tempered twisted representation assuming `TwistedInductionStatement`
and preservation of finite length, an invariant positive form preserved
by the origin, and tempered constituents. The ordinary twisted trace
is the specified one by construction. Taking the defining induction
formula at $j_Q(1)$ gives the twisted evaluation law.
