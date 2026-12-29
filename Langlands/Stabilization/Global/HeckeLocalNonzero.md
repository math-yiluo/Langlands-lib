# Nonvanishing on the slices at one place

`HeckeLocalNonzeroStatement` deduces a local test-space criterion from
`HeckeNonzeroStatement`. This is an auxiliary result for the use of local
components in Arthur, *The Endoscopic Classification of Representations*,
§3.5, p. 161, before (3.5.9).

Let $G$ be an affine group scheme locally of finite type over the number
field $F$. Fix Hecke data $D$ with trivial central subgroup and symmetries
$\sigma$. Assume `ProductAt` for some finite set $S$ and assume the
continuous real multipliers of the symmetric tests separate the identity
from every other adelic point (`SeparatesIdentity`).

At any place $v$, take the complex span of the slices
$$a\longmapsto f(\iota_v(a)y),$$
where $f$ ranges over global symmetric tests, $\iota_v$ inserts the local
coordinate and $y$ ranges over the kernel of the projection at $v$.
For any `TestAction` of this space on a nonzero Hilbert space with any
local Haar measure, some test acts by a nonzero operator. There is no
restriction on the position of $v$ relative to $S$. The statement imposes
no factorization of a representation and no irreducibility assumption.
