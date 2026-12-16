# The operator expansion with target multiplicities

`Langlands.Endoscopy.Packet.Induction.scalarExpansion` proves
[`ScalarExpansionStatement`](InductionStatement.md). Let $J$ be the induced
occurrences, $S$ the support of the target packet $P$, and $q:J\to S$ the
map `D.constituent`. Write $w(j)$ for `D.weight c j` and $c_s$ for
`D.scalar c s`. For arbitrary functions $\Theta_s$ on the test type and
$d\in\mathbb C$, the identity of functions is
\[
 d\sum_{j\in J}w(j)\Theta_{q(j)}
 = d\sum_{s\in S}m_P(s)c_s\Theta_s .
\]

The proof uses two conclusions of [`counting`](InductionCountingProof.md).
First, for $J_s=q^{-1}(s)$ the cardinality of $J_s$ equals that of the
fibre of `P.toSupport` over $s$. An occurrence lies in this latter fibre
exactly when `P.label i = s.val`, by `Subtype.ext_iff`. Keeping the same
occurrence thus gives an equivalence with `P.Fiber s.val`. Converting
between `Nat.card` and `Fintype.card` gives the equality `hmult`,
$|J_s|=m_P(s)$, with the multiplicity defined by the target packet.

Second, $w(j)=c_{q(j)}$. Indeed, disjointness determines the inducing
class from the target class, and multiplicity one within each induction
determines the marked summand. The input $c$ already assigns one value
to that summand across all copies of the inducing class. Each copy still
contributes a separate term.

After unfolding `ScalarComparison.expansion`, the proof keeps $d$ outside
and partitions the sum by $q$ using `Fintype.sum_fiberwise`. For $j\in J_s$,
both the weight and the function now depend only on $s$. Thus
`Finset.sum_const` gives $|J_s|$ copies of $c_s\Theta_s$. Using `hmult` and
`Nat.cast_smul_eq_nsmul` turns this repeated addition into multiplication
by the complex number $m_P(s)$, and `mul_smul` combines the two scalars.

This is the finite regrouping of $f_G(\psi,u)$ in the proof of Lemma 1.10.2,
pp. 31–32, especially the first display for $f_G(\psi,u)$ on p. 32, in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
There $d=[G:G^\circ]^{-1}$. The trace decomposition supplies the starting
expansion in that application. The finite identity needs no linear
independence of the characters or norm condition on the scalars.
