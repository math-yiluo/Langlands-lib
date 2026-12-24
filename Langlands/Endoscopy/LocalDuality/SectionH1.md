# Change of coefficients along a homomorphism with an equivariant section

This module proves two elementary facts about the map
`Langlands.Endoscopy.LocalDuality.mapContinuousH1 f hf` that an equivariant
homomorphism $f : G\to H$ of groups with an action of a topological group
$\Gamma$ (by `MulDistribMulAction`) induces on locally constant first
cohomology `StableOrbit.LocallyConstantH1`. Both assume an equivariant
homomorphism $s : H\to G$ with $f\circ s=\mathrm{id}$.

## Surjectivity

`mapContinuousH1_surjective_of_section`: the map is surjective. A locally
constant class of $H$ is represented by a locally constant cocycle $z$; the
cocycle $s\circ z$ (`TwistedConjugacy.mapCocycle s hs z`) is locally constant,
being the composite of $z$ with a function, and $f\circ s\circ z=z$.

## Injectivity

Assume further that the kernel of $f$ is central in $G$ and that every
locally constant cocycle $u$ with values in $\ker f$ is the coboundary
$u(\sigma)=b^{-1}\,\sigma(b)$ of some $b\in\ker f$.

`mk_eq_mk_mapCocycle_section`: under these hypotheses every locally constant
cocycle $z$ of $G$ is cohomologous to $s\circ f\circ z$. Put
$u(\sigma)=s(f(z(\sigma)))^{-1}z(\sigma)$, which lies in $\ker f$. Because
$\ker f$ is central, $u$ is again a cocycle: the cocycle law of $z$ and the
equivariance of $f$ and $s$ reduce its cocycle law to commuting
$u(\sigma)$ past $\sigma(s(f(z(\tau))))^{-1}$ (the private lemma
`mul_comm_aux` does the rearrangement). It is locally constant, so by
hypothesis $u(\sigma)=b^{-1}\sigma(b)$ with $b\in\ker f$. Then
$z(\sigma)=s(f(z(\sigma)))\,b^{-1}\sigma(b)$, and since $b$ is central,
$s(f(z(\sigma))) = b\,z(\sigma)\,\sigma(b)^{-1}$, which exhibits the two
cocycles as cohomologous via $b^{-1}$.

`mapContinuousH1_injective_of_section`: the map is injective. If two locally
constant classes $[z_1]$, $[z_2]$ have equal images, then $[f\circ z_1]=[f\circ z_2]$
in $H^1(\Gamma,H)$; applying `TwistedConjugacy.mapH1 s hs` and the previous
lemma gives $[z_1]=[s\circ f\circ z_1]=[s\circ f\circ z_2]=[z_2]$.

Both are direct cocycle computations; for the general exact sequence of
non-abelian cohomology attached to a central subgroup see Serre, *Galois
Cohomology*, I §5.7.
