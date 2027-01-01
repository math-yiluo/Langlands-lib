# Moving a phase inside an extension by zero

Consider a cartesian square with open immersion $j:U\to Y$ and pullback
$i:V\to X$ along $g:X\to Y$, with $a:V\to U$. Write $b:U\to Z$ for a
map supporting a twist $b^*K$. The comparison `openTwistIso` is

$$
g^* j_!(j^*A\otimes b^*K)\otimes P
\simeq i_!\bigl(i^*(g^*A\otimes P)\otimes (ba)^*K\bigr).
$$

Compact base change first replaces $g^*j_!$ by $i_!a^*$. `openTensor`
uses the derived projection formula for extension by zero to bring $P$
inside. Monoidality of pullback, compatibility with composition (`pullTwice`
and `pullSquare`), associativity and symmetry then give the displayed order.
The auxiliary dualizability results use the same monoidal comparison in the
ambient derived category. In particular `dualizable_pair` permits $A$ to
become dualizable only on the open under consideration when $P$ is already
dualizable globally.
