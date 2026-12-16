# Counting a fixed constituent across Levi occurrences

`Langlands.Endoscopy.Packet.Induction.counting` proves all four parts of
[`CountingStatement`](InductionStatement.md). Write $a(i)$ for the label of
Levi occurrence $i$ and $q_x(r)$ for the target label of summand $r$ in the
induction of class $x$. The induced occurrences are pairs $(i,r)$ with
$r\in D.\mathrm{Summand}(a(i))$.

## The inducing class and the two fibre counts

For $s$ in the support of the target packet, choose an occurrence labelled
$s$ and apply `D.matchOcc.symm`. The resulting pair `rep s` still has label
$s$ by `D.preserves`. Its first coordinate gives an occurrence of a class
inducing $s$. If two occurring classes induce $s$, their summand images
meet at $s$, so `D.Disjoint` forces the classes to agree (`inducing_eq`).

For any $x$ with `D.Induces x s`, the proof of `multiplicity_eq` constructs
bijections
\[
 P.\mathrm{Fiber}(s)\ \simeq
 J_s=\{(i,r)\mid q_{a(i)}(r)=s\}
 \ \simeq\ L.\mathrm{Fiber}(x).
\]
The first is the inverse of `D.matchOcc` restricted to these fibres. The
second sends $(i,r)$ to $i$, which has label $x$ by uniqueness. If two pairs
project to the same occurrence $i$, then both summands have label $s$ under
$q_{a(i)}$. Injectivity of this map by `D.MultiplicityFree` makes the pairs
equal. Conversely, for any $i$ labelled $x$, take the summand witnessing
`D.Induces x s` to obtain a preimage. Applying `Fintype.card_congr` gives
$m_P(s)=m_L(x)$, including every repeated occurrence of $x$.

The third conclusion compares the fibres of `P.toSupport` and
`D.constituent` over a point of `P.Support`. Here the restriction of
`D.matchOcc` alone suffices. Equality of underlying labels gives equality
in the support subtype, and `Nat.card_congr` gives the cardinality identity.

## Descent of the weight

The input $c_x(r)$ already assigns the same value to every copy of a
marked summand. For equal target labels $q_x(r)=q_y(u)$ with $x,y$ occurring,
`weight_eq` first identifies $x=y$ by `inducing_eq`. Now $r$ and $u$ belong
to the same summand type and injectivity gives $r=u$. Applying this to any
induced occurrence and `rep` of its constituent proves
\[
 D.\mathrm{weight}(c)=D.\mathrm{scalar}(c)\circ D.\mathrm{constituent},
\]
since `D.scalar` uses precisely this representative. No equality between
pairings on different copies enters the proof.

These are the finite counting and scalar indexing steps of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, proof of
Lemma 1.10.2, pp. 31–32 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
