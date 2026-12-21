# Units on the embeddings of a root field

For the quadratic character of a symmetric root orbit in
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, p. 7, the middle term of the
[norm sequence](RootNormSequence.md) comes from restriction of scalars
of the multiplicative group. `RootOrbitUnits` gives its geometric
coordinates. For $L/F$ the root field and $\Omega$ an overfield,
use one unit $b_i$ of $\Omega$ per $F$-embedding $i:L\to\Omega$, with

$$ (\sigma b)_i=\sigma(b_{\sigma^{-1}i}). $$

`diagonal` sends a unit $x$ of $L$ to $(i(x))_i$. Given a tower
$F\subset L\subset\Omega$, normality over $F$ and the Galois property
over $L$ suffice for `exists_diagonal`. A fixed tuple has its value
at the distinguished embedding fixed by the automorphisms over $L$,
so this value comes from $L$. Transitivity on embeddings then recovers
the entire tuple.

When $L/F$ is finite and $\Omega/F$ is algebraic, `action_lc` proves
local constancy of the orbit maps. The fixing subgroup of each embedded
field is open and the stabilizer of each coordinate value is open.
Only finitely many coordinates need to be considered simultaneously.
