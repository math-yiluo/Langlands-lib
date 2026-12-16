# The full centralizer from the signs of an elliptic torus

`Langlands.Endoscopy.Real.realTorusCentralizer` proves
[`RealTorusCentralizerStatement`](RealTorusCentralizerStatement.md) for the
factorization supplied there. The proof uses the given lift, tuple of weights
and conjugating element. It requires no ordering or positivity condition on
the weights.

## Transporting the signs

Write $\rho=\phi^{\mathrm{std}}$ and let $\sigma$ be the standard image of the
factored section `hf.sectionOf k`. The standard realization sends the element
$(g,1)$ to $g$ since the component of the identity acts by the identity.
Applying it to the factorization equation gives $g\rho(w)=\sigma(w)g$.

For a tuple $s$ of pair signs and a component $a\in\{\pm1\}$, let $A(s,a)$
be the image of `hf.signExtension he (s,a)` under `assemble`. By
`IsEllipticLift.signExtension_mem`, this element commutes with every
$\sigma(w)$. Define
$$
E(s,a)=g^{-1}A(s,a)g.
$$
Multiplying $\rho(w)E(s,a)$ on the left by $g$ gives
$\sigma(w)A(s,a)g=A(s,a)\sigma(w)g=gE(s,a)\rho(w)$. Cancellation therefore
allows us to restrict the codomain of $E$ to the full centralizer of $\rho$.
The homomorphism is injective by `IsEllipticLift.signExtension_injective`,
`assemble_bijective` and injectivity of conjugation.

## Exhaustion and the component

The lemma `signs_bijective` uses `orthogonalBlockCentralizer` for the given
multiplicity-free decomposition $D$. The full centralizer is finite, and the
isomorphism in `D.SignDescription` gives it the cardinality of the functions
from `Fin n` to $\mathbb Z/2\mathbb Z$. The hypothesis `D.HasRealLines`
gives $n=m+2$. On the torus side `Half m` has $m+1$ elements, so the source
has $2^{m+1}\cdot 2=2^{m+2}$ elements. The injection is consequently
bijective. This argument retains the specified formula for $E$ without
choosing a correspondence between the torus pairs and the blocks.

Taking determinants in $gE(s,a)=A(s,a)g$ and using $\det(g)=1$ gives
$\det E(s,a)=\det A(s,a)$. The first assertion of `evenParameterCentralizer`
identifies the left side with the complex image of `parameterComponent` at
$E(s,a)$. By `det_assemble` the right side is the complex image of $a$.
Injectivity of the integer cast into $\mathbb C$ gives the required equality
of signs.
