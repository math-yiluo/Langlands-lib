# Local factors of one copy in the dihedral comparison

`DihedralProductsStatement` derives the labelling and `CopyProducts`
used in `DihedralMultiplicityStatement`. It applies the local product
calculation in Arthur, *The Endoscopic Classification of Representations*,
§3.5, pp. 161–162, around (3.5.9)–(3.5.11), to the single-copy traces
in the discrete term of §3.3, p. 143, (3.3.9)–(3.3.10). The intended
local lists are those used to check split type (a) in Labesse and
Langlands, *L-indistinguishability for SL(2)*, pp. 762, 766, 773–775,
Proposition 6.7. The assertion is an analytic deduction for any ordinary
stage satisfying the hypotheses. It does not use the sign formula.

Fix the discrete model $D$, a radius $t$, a class $c$ with the identity
quotient, and an admissible level $S$. Assume coverage of the fibre and
trace class of its compressed operators. Its parts $a$ are global
isotypic parts. `Visible` means that the part has a nonzero vector fixed
by the compact level off $S$. Use `PacketTest` to specify the finite
set of places (including infinity), local representations and their
local test spaces. Assume unitary local actions and separation of the
labels by their traces.

* `Occurs` at $v$ means that a nonzero bounded linear map intertwines
  the local representation with the chosen copy in $a$, restricted
  along insertion at $v$. Require such a label at every displayed place
  separately for each visible part. The maps may be chosen independently.
* `Calibrated` compares global Haar measure restricted to the support of
  the outside unit with the product of the local measures. On one
  measurable set of positive finite product volume the two real volumes
  agree after projection to the displayed factors. The scalar in
  `HaarData.Calibrated` is one, as `ProductAt.tensor` includes the
  outside unit with no additional scalar.

The spherical copy, individual factors, outside Haar, spherical tensor
and pure tensor statements are explicit premises. Under these assumptions
there is a unique labelling of the parts by optional tuples giving the
single-copy character formula on all products at the specified level.
The label is absent exactly for invisible parts, whose single-copy trace
vanishes on these products. A tuple $b$ is the label exactly when the
part is visible and every $b_v$ occurs at $v$. In this case the trace is
$\prod_v\operatorname{tr}\pi_{v,b_v}(h_v)$ on the product with local
factors $h_v$. The result prescribes neither occurrence of a given tuple
in the discrete fibre nor the dimension of any multiplicity space.
