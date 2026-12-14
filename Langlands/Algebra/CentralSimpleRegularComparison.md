# The regular bimodule as a cyclic model

Let $A$ be central simple over $K$ and $i$ a $K$-algebra embedding of a field $F$ into $A$. On $L\otimes_{\mathbf Q} A$ the action of $L\otimes_{\mathbf Q}(F\otimes_K A)$ uses right multiplication by $i(b)$ and left multiplication by $a$ for a tensor $b\otimes a$. The two actions agree on $K$, so `jointAction` defines the rational action, which `regularAction` extends to $L$.

The identity generates this module under left multiplication by elements of $A$ and the scalars. Each commuting endomorphism is right multiplication by its value at the identity, and this value centralizes the image of $F$. When that centralizer is commutative, the endomorphism ring is therefore commutative, giving `regularModel`.

`exists_regular_frame` assumes $F$ and $A$ are finite-dimensional over the rationals. A faithful representation over $L$ of dimension $\dim_{\mathbf Q} A$ is then isomorphic to the regular bimodule under the same centralizer hypothesis. Indeed `joint_semisimple` gives semisimplicity, faithfulness gives annihilator containment, and `CyclicModel.exists_equiv` supplies an intertwiner. Evaluation on pure tensors yields the stated formula.
