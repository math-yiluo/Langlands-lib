# From pure tensors to the basis used in character products

Arthur, *The Endoscopic Classification of Representations*, §3.5,
p. 161, uses a product of local families and the complementary unit
in (3.5.9). `HeckePureTensorsStatement` gives a sufficient condition for
the Hilbert basis and the measure normalization used in `HeckeTensor`
for this localization. It assumes `HeckeOutsideHaarStatement` and
specializes to a trivial central subgroup.

Fix a product at a finite set $S$. Denote the outside units in the
projection kernel by $U$ and the outside test by $u$. Identify the
product of the place groups in $S$ with a product of second countable
locally compact Hausdorff topological groups $H_v$ by a topological
group isomorphism. Write $p$ for projection followed by this map and
$i$ for insertion after its inverse. Let $R$ and $P_v$ be the global
and local test actions, with Haar measures $M$ and $N_v$.

`PureTensors` asks for a continuous multilinear map $a\mapsto T(a)$
from the tuple of local spaces to the global Hilbert space. Its values
are fixed by $U$ and their closed linear span contains every fixed vector.
The two identities required of this map are

$$
 \langle T(a),T(d)\rangle=\prod_v\langle a_v,d_v\rangle,\qquad
 R(i(h))T(a)=T((P_v(h_v)a_v)_v).
$$

For a complex test scaling $b$, `Calibrated` requires one measurable set
$E$ of finite positive measure for $N=\prod_v N_v$ such that

$$
 b\, M(p^{-1}(E)\cap\{u\ne 0\})=N(E).
$$

Both volumes in this equation are real volumes coerced to the complex
numbers. The conclusion supplies a `ProductBasis` for $U,u,p$ with
positive Haar scalar $c$ satisfying $bc=1$. In particular, the local
matrix coefficients on its tensor indices multiply to the global
coefficient times $u$ on the support of $u$. The existence of the pure
tensor realization and the volume comparison are hypotheses.
