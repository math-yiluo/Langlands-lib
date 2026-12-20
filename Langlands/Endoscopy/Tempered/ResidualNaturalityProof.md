# Naturality of the paired residual action

`Langlands.Endoscopy.Tempered.residualNaturality` proves
[`ResidualNaturalityStatement`](ResidualNaturalityStatement.md). Write $G$ for
the full residual group, $H$ for the subgroup of points of its identity component,
$\rho=\pi_a$ and $\tau=\pi_b$ for the full models of two packet occurrences, and
$c=\langle s,\pi_a\rangle$, $d=\langle s,\pi_b\rangle$ for their pairings.
For every $H$-intertwiner $f$ between the restrictions the theorem gives

$$ f\,(c\rho(\epsilon))=(d\tau(\epsilon))\,f. $$

The paired operator comes from AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.10
(p. 30) and Lemma 6.3.1(1) (pp. 106–107). The passage to the connected
subgroup is motivated by Remarks 1.6.2 and D.2.2 (pp. 22–23 and 182) and
the extension convention on p. 181. The argument below derives the compatibility
from the given packet data. In particular, the precise change of pairing under
the determinant twist is a hypothesis of `PacketAction`.

## Full intertwiners

`paired_full` uses irreducibility of both full models. A full intertwiner is
zero or gives an equivalence. In the latter case `same_label` identifies the
smooth isomorphism classes of the chosen representatives, so the hypothesis
on equal labels gives $c=d$. The full intertwining identity at $\epsilon$ then
gives the result. This handles every group outside the even orthogonal case,
since there every element lies in $H$.

## Separating the two actions

In the even orthogonal case, let $e$ be the given involution outside $H$ and
$\chi$ the character with values $1$ on $H$ and $-1$ elsewhere. Put
$j=\tau(e) f \rho(e)$. For $z\in H$, the element $eze$ belongs to $H$ by
multiplicativity of $\chi$. Applying the intertwining identity there and
using $e^2=1$ shows $j\rho(z)=\tau(z)j$. For $z\notin H$, the two elements
$ez,ze$ lie in $H$. Their intertwining identities give

$$ j\rho(z)=\tau(z)f,\qquad f\rho(z)=\tau(z)j. $$

Thus `split_map` gives a full intertwiner $p=f+j$ into $\tau$ and a full
intertwiner $q=f-j$ into the twist $\chi\otimes\tau$. Their sum is $2f$.

## Identifying the negative part

The twist is irreducible by `isIrreducible_twist_iff`. Suppose an equivalence
$\rho\simeq\chi\otimes\tau$ is given, as happens when $q\ne0$. It transports
admissibility to the twist. The character $\chi$ is locally constant because
$H$ and its complement are open. By `Character.distribution_eq_of_equiv` and
`Character.distribution_twist_weightedTest`, the trace of $\rho$ at a test
$F$ is the trace of $\tau$ at $\chi F$. On a test supported in component
$t\in\mathbb Z/2$, the function $\chi F$ equals $(-1)^t F$ pointwise.
Hence `theta_component` gives exactly the trace prescribed by `DetTwist.trace`
for the twisted label of $b$. `ComponentTests.split` extends the equality to
all tests by additivity. Independence makes the full character map injective,
so `twisted_label` identifies the label of $a$ with this twisted label.

The packet permutation sends $b$ to an occurrence with that label. Equality
of pairings for equal labels and `PacketAction.weight` now give
$c=(-1)^{\det s}d=\chi(\epsilon)d$, since $\epsilon$ is $1$ for $s$ in the
kernel of the determinant and $e$ otherwise. The two factors of
$\chi(\epsilon)$ cancel in

$$ (\chi(\epsilon)d)\,(\chi\otimes\tau)(\epsilon)=d\tau(\epsilon). $$

Consequently `paired_full` gives the desired identity for $q$ as well as for
$p$, including when either map vanishes. `paired_restriction` adds these
identities and cancels the scalar $2$ over $\mathbb C$. This works for distinct
occurrences even when their full labels agree.
