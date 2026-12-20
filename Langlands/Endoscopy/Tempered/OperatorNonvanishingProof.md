# Nonvanishing of the operator sum from a Whittaker line

`Langlands.Endoscopy.Tempered.operatorNonvanishing` proves
[`OperatorNonvanishingStatement`](OperatorNonvanishingStatement.md). Write
$W(V)$ for the space `functionals U χ` of $(U,\chi)$-equivariant linear
functionals on a representation $V$. Write $A$ for `operatorSum μ R hR T`, so
that $A(f)=\sum_b\operatorname{tr}(R_b(f\,d\mu)\,T_b)$. The proof determines
the eigenvalue of $T_{b_0}$ on the line $W(R_{b_0})$ only up to being
nonzero. It then reduces to the case of eigenvalue one, which is the case
treated by `genericCoefficient`.

## The eigenvalue on the Whittaker line

Since $\dim W(R_{b_0})=1$, `Module.nontrivial_of_finrank_pos` makes this
space nontrivial, so it contains some $\Omega\neq0$. The pullback
$\Omega\circ T_{b_0}$, which is `Whittaker.functionalsComap` along $T_{b_0}$,
lies in the same line. By `finrank_eq_one_iff_of_nonzero'` there is
$c\in\mathbb C$ with
$$\Omega(T_{b_0}v)=c\,\Omega(v)\qquad\text{for all }v.$$
If $c=0$, write any vector as $v=T_{b_0}w$, using the surjectivity of
$T_{b_0}$. Then $\Omega(v)=c\,\Omega(w)=0$. Thus $\Omega=0$, a contradiction.
Hence $c\neq0$.

## Rescaling the family

Put $S_b=c^{-1}T_b$ for every index $b$. Each $S_b$ is again an
intertwining endomorphism of $R_b$. The two hypotheses of
`fixesGenericOfWhittaker` hold for $S$. If $W(R_b)\neq0$, then $b=b_0$ by
the vanishing hypothesis on the other members. There $W(R_{b_0})$ is a line,
and
$$\Omega\circ S_{b_0}=c^{-1}\,c\,\Omega=\Omega,$$
with $\Omega\neq0$. Hence `FixesGeneric S D U χ` holds: every $S_b$ acts as
the identity on every generic summand of the splitting $D_b$.

Now `genericCoefficient` applies to $S$ with the same $b_0$, the same
dimension hypothesis and the same vanishing hypothesis. The proof uses only
its last conclusion. This gives a Schwartz–Bruhat function $f$ with
$\Theta_a(f)=1$ for every generic occurrence $a$ and $\Theta_a(f)=0$ for every
other occurrence. It also gives $\operatorname{operatorSum}(S)(f)=1$.

## Returning to the original family

In each summand, `BaseChange.twistedDistribution_smul` moves the scalar out
of the twisted distribution. Hence
$$\operatorname{operatorSum}(S)=c^{-1}A,$$
and $c^{-1}A(f)=1$ gives $A(f)=c\neq0$. The character values of $f$ are
already those the statement requires.

Finally let $\Psi\in W(R_{b_0})$. Because $\Omega\neq0$ spans the line,
`finrank_eq_one_iff_of_nonzero'` writes $\Psi=a\,\Omega$ for some
$a\in\mathbb C$. Then
$$\Psi\circ T_{b_0}=a\,c\,\Omega=A(f)\,\Psi.$$

## Scope

The value $A(f)$ is the eigenvalue $c$ of $T_{b_0}$ on the Whittaker line.
The theorem asserts only that this value is nonzero and that it is realized
by an interpolating test. Surjectivity is used only for $T_{b_0}$; the
operators on the other members are arbitrary intertwining endomorphisms.
Beyond the statement, the proof imports only the modules
`Langlands.Endoscopy.Tempered.GenericCoefficientProof` and
`Langlands.Endoscopy.Tempered.FixesGenericOfWhittakerProof`. It uses no
transfer, stabilization or regular-test input. The sources for this use are
listed on the statement's page.
