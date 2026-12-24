# Power series and arithmetic Frobenius

Let $F$ be a nonarchimedean local field with residue field $k_F$.
`LocalDisc t` gives an isomorphism $k_F[[X]]\simeq\mathcal O_F$ carrying
$X$ to $t$ and inducing the identity on constants modulo the maximal ideal.
It also requires a comparison property. Given a finite field $k$ in the same
universe, a map $k\to k_F$, and a ring map $k[[X]]\to\mathcal O_F$ with
this residue map on constants and the same image of $X$, the latter map is
coefficient extension followed by the isomorphism.

In positive characteristic and for $t$ of order one, `LocalDisc.nonempty`
constructs these data from `CommutativeAlgebra.perfectDisc`. Completeness
comes from the local field structure, and the embeddings and residue maps
supply the characteristic hypotheses. `constants` embeds $k_F$ into $F$.
For a local map of integer rings taking the specified parameter to the new
parameter, `natural` applies the comparison property to its composite with
the first isomorphism. The resulting map on series acts by the induced
residue homomorphism on every coefficient.

For a finite unramified stage $K/F$, choose coordinates on $K$ with parameter
from $F$. `PrimeDescent.UnramifiedStage.frobenius_disc` identifies the action
of the chosen arithmetic Frobenius with the $|k_F|$-power map on coefficients.
To see this, transport the residue action to the spectral integer ring and use
`finiteUnramifiedFrobenius_residue`. Frobenius fixes the parameter since it
fixes $F$, so the comparison property applies. This gives the compatibility
needed to use unramified series expansions in local approximation.
