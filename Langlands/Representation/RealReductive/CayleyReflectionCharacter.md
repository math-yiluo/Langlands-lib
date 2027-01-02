# Reflection products and the sign annihilator

Let $F$ be a relative coroot family and $I$ a subset of its indices.
`ActsByCorootReflections I g` says that $g$ fixes the common kernel of the
real roots pointwise, negates the coroots indexed by $I$, and fixes the
others. These conditions determine the action on the original Cartan by
`exists_kernel_add_coroots` from `CayleySignImage`. The linear form
`reflectionForm I` sums the coordinates indexed by $I$ over $\mathbf F_2$.
Evaluation on coordinate vectors recovers the subset.

Assume `IsConnectedRealPoints`, take $g$ in the zero group with this
Cartan action, and take a character $\chi$ of the compact Cartan part
with $\chi(m_i)=-1$ for $i\in I$. Write $s(b)$ for `compactSigns` at a
compact Cartan point $b$. The theorem `ActsByCorootReflections.conj_character`
shows that $gbg^{-1}$ is in the same compact Cartan part and
$$
\chi(gbg^{-1})=(-1)^{\sum_{i\in I}s(b)_i}\chi(b).
$$
Consequently `PreservesCompactCharacter`, which tests equality of the two
values whenever both arguments are in the compact Cartan part, is equivalent
to membership of `reflectionForm I` in `signDual`. If the inducing
representation also meets `HasParityAt` at each index in $I$, the form
belongs to `parityDual`.

This extends the single-reflection calculation in `RealCartanRootReflection`.
The action of $b$ on the compact direction in `CayleyCartanSigns` gives
$w_i b w_i^{-1}=b$ or $m_i b$ according to the bit $s(b)_i$. Remove $i$
from the support by replacing $g$ by $g w_i^{-1}$. This leaves all the
other coroot actions unchanged by strong orthogonality. The new element fixes
the $i$-th coroot and hence commutes with $m_i$ by `CayleyLeviCenter`.
The character formula follows by induction. For empty support the element
centralizes the Cartan algebra, and the Cartan subgroup is abelian by
`commute_of_mem_cartanSubgroup`.
