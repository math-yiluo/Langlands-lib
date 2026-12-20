# Recovering the twisted match on the refined GL Levi

`Langlands.Endoscopy.TwistedGL.recoverRowMatch` proves
[`RecoverRowMatchStatement`](RecoverRowMatchStatement.md). A single twisted
match of the outer tensor of row quotients determines all opposite weight
space dimensions. In every matched realization it also gives equivalences
of the outer quotients and of the individual tempered blocks.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, pp. 67–69, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Section 3.3 groups the summands at exponent $\alpha$ into $V^{(i)}(\alpha)$
and orders these spaces within each outer block by decreasing exponent.
The opening of §3.4 passes from $w(\pi_\psi\circ\theta)\simeq\pi_\psi$ to
$w\theta(M_1)w^{-1}=M_1$ and $w(\tau_1\circ\theta)\simeq\tau_1$.
The proof below recovers the numerical and representation data behind
this passage from the row quotient hypotheses over a p-adic field.

## Comparing the rows before matching the refinement

Fix the family $J_0$ witnessing `HasTwistedLeviMatch`. Write $L_i(j)$ for
`A.levels i j` viewed as an integer and $m_i(x)$ for `A.width i x`.
The real exponent is $L_i(j)/2$, and the block rank is $m_i(L_i(j))$.
`Strings.rowWeights_strictAnti` gives strict decrease because the list
contains each distinct doubled exponent once.

For target row $i$ the original source row is
$k=\operatorname{rev}(\sigma^{-1}i)$. The pinned twist reverses the inner
order, twists the blocks and negates the exponents. `pinnedRows` transports
temperedness, strict decrease and the unitarizable irreducible quotient
property to these reversed rows. Reindexing by $\sigma^{-1}$ gives the
source family on the permuted reversed outer shape. At this point the
hypothesis identifies only the outer shape and the transported outer
quotient family with those used in the tensor equivalence.

`recoverRefinement` eliminates these two identifications and applies
`blockIsoOfTensorEquiv` to the given tensor equivalence. Both sets of
factors are irreducible by the quotient hypotheses. For each outer block
we therefore have a smooth isomorphism of irreducible quotients of two
standard modules of the same positive rank. `rowDatum` presents each
standard module as ordered tempered Langlands data. Applying
`glRegularLanglandsDataUniqueness` gives an order isomorphism $a$ of the
inner index sets, smooth isomorphisms of the corresponding tempered
factors after rank transport, and the equalities

$$
 m_k(L_k(\operatorname{rev}j))=m_i(L_i(a j)),\qquad
 -L_k(\operatorname{rev}j)/2=L_i(a j)/2.
$$

## Recovering widths and individual factors

In `Strings.width_of_ordered_match`, `Strings.levels_rev` turns the second
equality into $L_k(j)=L_i(a j)$ by cancellation of the factor $1/2$ and
injectivity of the integer cast. For $x$ in the support of $k$, choose
$j$ with $L_k(j)=x$. The rank equality and `Strings.width_neg` give
$m_k(-x)=m_i(x)$. If $x$ is absent in row $k$, surjectivity of $a$ and
of the level enumeration in row $i$ exclude it there as well. An absent
weight has width zero since a nonzero sum would exhibit an occurrence.
Symmetry of $m_k$ then gives the same equality for all $x\in\mathbb Z$.
Together with the outer shape equality this is `Strings.Matches`.

The rank equalities also identify the two refinements by
`BlockShape.eq_of_orderIso` in each row. After eliminating this equality,
the order isomorphism on a common finite chain must be the identity.
The first heterogeneous equality in `IsMatchedRows` identifies the
permuted pinned family with the given $\delta'$. The factor isomorphisms
from ordered uniqueness thus yield `BlockEquivalences` from $\delta'_i$
to $\delta_i$ at the same indices.

## Arbitrary realizations of the quotients

Now let $J$ be any family satisfying `UnitaryRowQuotients` and let
$\delta',J',q'$ be matched to the given row maps $q$. With the width
match proved, `matchedRows` gives the quotient property for $J'$.
In `outerEquivalences`, `twistedProductInducedIso` induces the recovered
factor isomorphisms at the common exponents. Transport along this
isomorphism makes $J'_i$ and $J_i$ irreducible quotients of the same
standard module. `glRegularLanglandsHeadExistence` supplies its irreducible
head. `IsIrreducibleHead.nonempty_equiv_of_quotient` identifies both
quotients with that head, and composing one equivalence with the inverse
of the other gives $J'_i\simeq J_i$. The conclusion asserts existence
of the equivalences and leaves their scalar normalization open.
