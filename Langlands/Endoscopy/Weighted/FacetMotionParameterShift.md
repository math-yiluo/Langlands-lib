# The translation between the source and target torus shifts

Let $C$ realize $t$, and let $a,b$ be full torus shifts at tame points
$v,w$ for the same tame frame. Their values on every character $\chi$
are the prescribed tame powers $\varpi^{v(\chi)}$ and
$\varpi^{w(\chi)}$, respectively.
Put $A=C.\mathrm{point}(a)$, $B=C.\mathrm{point}(b)$
and $c=AB^{-1}$. Assume $d=w-v$ is invariant under all transport weight
maps. The translation by $c$ changes the map $g\mapsto A^{-1}gA$ into
$g\mapsto B^{-1}gA$. Two facts allow one to apply a tangent test for
translated charts to the [constrained fibre](FacetMotionParameterFibre.md).

## Field of definition

For every character $\chi$, the value on $ba^{-1}$ is
$\varpi^{d(\chi)}$ by the addition rule for tame powers. The denominator
of the difference is still prime to the residue characteristic, and the
power belongs to the tame field. If $\sigma$ fixes that field, choose a
tame operator realized by $\sigma$. In the torus action given by
`Chart.Realizes`, $\sigma$ carries the value at $\chi$ to the value at
the transported character on the translated torus point. The original
point has precisely that value at the transported character by invariance
of $d$. Surjectivity of the weight maps and separation by characters
give $\sigma(BA^{-1})=BA^{-1}$. Taking inverses proves
`Chart.OriginModel.ratio_tame` for $c$.

## Integrality of the correction

For every $\sigma$ in the full Galois group, commutation of $A$ and $B$
gives

$$
A(c^{-1}\sigma(c))A^{-1}
 = \big(B\sigma(B)^{-1}\big)\big(A\sigma(A)^{-1}\big)^{-1}.
$$

The right side is the ratio of the two origin corrections. The
[correction ratio formula](FacetMotionGalois.md) gives an integral
section of the model with this generic point. This proves
`Chart.OriginModel.ratio_integral`.

These two lemmas verify the hypotheses on the translation in
[tangent detection](FacetOriginParametersProof.md) for the
[direction kernel](FacetDirectionKernelParametersProof.md).
