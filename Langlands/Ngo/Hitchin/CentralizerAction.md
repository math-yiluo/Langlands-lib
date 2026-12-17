# The centralizer action on a Higgs pair

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.3.2, p. 58,
uses the homomorphism from $J_a$ to the automorphisms of a Higgs pair
$(E,\phi)$ of characteristic $a$. This module constructs the action on
$E$ over the family $S\times_B X$ from `StabilizerEvaluation` for the
coefficient map $\chi:V\to C$ and the commutative group scheme $J/C$.
`TwistedStabilizer` describes how to obtain such evaluation data from
compatible data before a line twist. The construction here works for
any such input.

## Evaluation in a frame

Let $P$ be an object of `HiggsFiber X a χ h`. For any test scheme $W$
over the family and any $r\in E(W)$, `parameterAt_eq` identifies the
restriction of $a$ with the characteristic of `fieldAt` $r$. Evaluating
in the stabilizer of this field and transporting along the two group
base change equivalences gives a group homomorphism
$e_r:J_a(W)\to G(W)$, called `HiggsFiber.evaluate`. It is natural in
$W$, fixes the field at $r$, and satisfies
$e_{gr}(j)=g e_r(j)g^{-1}$ by equivariance of the field and the
conjugation law for stabilizer evaluation.

## Left torsors

The simultaneous left action used to form the diagonal quotient of a
left $J_a$-torsor and $E$ requires the second factor to transform by
$T_j(r)=e_r(j^{-1})r$. Indeed, translating the first factor by $j$ then
has the same class as applying $T_{j^{-1}}$ to the second factor.
Conjugation gives $T_j(gr)=gT_j(r)$. Thus
$T_i(T_j(r))=e_r(j^{-1})e_r(i^{-1})r=T_{ij}(r)$.

Naturality gives a scheme morphism by evaluation on the universal pair
of points. `HiggsFiber.action` equips it with the action laws.
`action_commute` and `action_field` show that it acts by automorphisms
of the pair. Since a morphism of pairs preserves the field and commutes
with $G$, it intertwines these actions (`action_compatible`). The
quotient by the diagonal action is a separate construction.
