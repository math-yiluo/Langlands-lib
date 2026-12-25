# Parabolic descent to corrected orbital integrals: the proof

`Langlands.Endoscopy.Weighted.Unramified.parabolicFiber` proves
[`ParabolicFiberStatement`](ParabolicFiber.md). The statement combines the
integration step after (6.2) in Arthur, *The local behaviour of weighted
orbital integrals*, §6, pp. 250–252, with the change to radical coordinates.
It is used for the central parameter of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–196. The proof
constructs nothing. It uses the parabolic data and the radical cover given by
`MovingOrbit.Parabolic` and combines two results:

- `ParabolicIntegralStatement` ([statement](ParabolicIntegral.md)), proved
  by `parabolicIntegral` in `Langlands.Endoscopy.Weighted.ParabolicIntegralProof`;
- `RadicalFiberStatement` ([statement](RadicalFiber.md)), proved by
  `radicalFiberStatement` in `Langlands.Endoscopy.Weighted.RadicalFiberProof`.

The module contains the reduction `ParabolicFiberStatement.of_inputs`, which
derives the statement from these two propositions taken as hypotheses. The
theorem `parabolicFiber` applies the reduction to the two proofs. The universe
levels match. `ParabolicIntegralStatement` is used at the levels of the
ambient group $G$, its space $X$, the Levi group $M$ and its space $Y$.
`RadicalFiberStatement` is used at the levels of $M$ and $Y$, since it is
applied to the Levi orbit.

## Notation

For a moving orbit $P$ write
$$
P.\mathrm{integral}_\nu(b)=\delta_P(b)\int\Psi^P_b\,d\nu,\qquad
\Psi^P_b(Hg)=f(g^{-1}p_bg)\,\omega(g)\,v_b(g),
$$
for `MovingOrbit.integral` and `MovingOrbit.integrand`. The function
$\Psi^P_b$ is `twistedIntegrand B (P.p b) H (P.hp b) P.ω P.hω P.f (P.v b)
(P.hv b)`.

## A congruence lemma

`twistedIntegrand_congr` says that `twistedIntegrand` depends only on the
point, the character and the test. If $\delta=\delta'$, $\omega=\omega'$ and
$f=f'$, then the two integrands are equal, whatever proofs of the centralizer
condition and of the triviality of the character on $H$ are supplied. The
proof substitutes the three equalities. The two remaining proof arguments are
then equal by proof irrelevance, and both sides agree by `rfl`.

## The reduction

In `ParabolicFiberStatement.of_inputs`, unpacking `P.Parabolic S ν` gives
the Levi data: the group $M$, the twisted space $C$ on $Y$, the subgroup $A$,
the parabolic measures $D$, the Levi orbit $Q$, a Schwartz–Bruhat test $f$
and a continuous coefficient $c$ on the compact group. It also gives the
following facts. First, $\nu=D.r.\nu$, which is substituted. Next, $P.f=f$,
the character $\omega=P.\omega$ is continuous and trivial on the radical
$D.P.U$, $Q.f$ is `D.compactConstant P.ω c f` and
$Q.\omega=\omega\circ D.P.i$. Further, $Q$ has a `MovingOrbit.Cover` for
$D.l.\nu$. Finally, there is a generic condition at $b$.

**The comparison at one generic point.** The auxiliary claim `key` holds
for $b$ near one in `positions F S`, in the germ of that generic condition.
It says that integrability of $\Psi^P_b$ for $D.r.\nu$ implies integrability
of $\Psi^Q_b$ for $D.l.\nu$ and
$$
P.\mathrm{integral}_{D.r.\nu}(b)=Q.\mathrm{integral}_{D.l.\nu}(b).
$$
At such $b$ the generic condition gives three things. The first is
$p_b=D.P.j(q_b)$, where $q_b$ is the Levi point `Q.p b`. The second is a
commutator Jacobian $a\ge0$ at $q_b$ with $\delta_P(b)=\delta_Q(b)\,a$.
The third is the separation $v^P_b(x)=v^Q_b(r)\,c(k)$ at
$x=D.P.i(r)\,n\,k$ wherever $P.f(B.\mathrm{conj}\,x\,p_b)\neq0$. Rewriting
with $P.f=f$ and $p_b=D.P.j(q_b)$ turns the separation into the form
required by `ParabolicIntegralStatement`. The centralizer condition
$H\le B.\mathrm{centralizer}(D.P.j(q_b))$ is `P.hp b` transported along the
same equality.

By `twistedIntegrand_congr`, $\Psi^P_b$ is the ambient integrand $F$ of
`ParabolicIntegralStatement` at the point $D.P.j(q_b)$, with character
$\omega$, test $f$ and weight $v^P_b$. In the same way, $\Psi^Q_b$ is its
Levi integrand $L$ at $q_b$, with character $\omega\circ D.P.i$, test
`D.compactConstant ω c f` and weight $v^Q_b$. Applied to $D$, $\omega$, $c$
and $f$, the second part of `ParabolicIntegralStatement` gives
integrability of $L$ for $D.l.\nu$ and the identity
$$
a\int F\,d(D.r.\nu)=\int L\,d(D.l.\nu).
$$
Its inputs are the point $q_b$, the Jacobian $a$, the triviality of
$\omega$ on $D.P.U$ and on $H$, the weights $v^Q_b$ and $v^P_b$ with their
invariance, the separation and the integrability of $F$. Then
$$
\delta_P(b)\int F\,d(D.r.\nu)=\delta_Q(b)\,a\int F\,d(D.r.\nu)
=\delta_Q(b)\int L\,d(D.l.\nu),
$$
which is the asserted equality of the two normalized integrals.

**Integrability of the Levi family.** The hypothesis gives integrability of
$\Psi^P_b$ for $\nu$ eventually in `𝓝[positions F S] 1`. Intersecting this
germ with that of `key` gives integrability of $\Psi^Q_b$ for $D.l.\nu$ in
the same germ.

**The radical fibre.** `RadicalFiberStatement` applies to $Q$, the measure
$D.l.\nu$, the cover of $Q$ and this eventual integrability. It gives $g$ in
the complex span of `correctedTerms F I S` with
`GenericEq S (Q.integral D.l.ν) g`. By `eventually_nhdsWithin_iff`, this is
the eventual equality $Q.\mathrm{integral}_{D.l.\nu}=g$ in
`𝓝[positions F S] 1`. Intersecting with the germs of `key` and of the
integrability hypothesis gives $P.\mathrm{integral}_\nu(b)=g(b)$ eventually
in the same filter. The same equivalence converts this back into
`GenericEq S (P.integral ν) g`.
