# Fourier descent at an elliptic semisimple class

`Diagram.FourierDescent` isolates the linear argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.12, pp. 97–101, especially the passage from regular elliptic transfer to prescribed stable orbital integrals near zero on pp. 100–101. It works at a single class for a given linear map `T` from the orbital quotient to the elliptic product.

The finite sets `Y` and `I` index source and target descents. The `source` submodule lies in the cuspidal subspace and models classes localized near the chosen class. Its descent `down` has image `admissible` in the family of spaces `A y`. The target descents `stable i` have values in `B i` and `germ i` passes to `G i`. The identity `descent` expresses each stable descent of a transfer as the weighted sum of transfers of source descents. The spaces may already incorporate quotients and symmetry conditions.

The inputs include preservation of `admissible` by the componentwise Fourier operators scaled by `gammaA`, and compatibility of transfer with the scaled operators after passage to target germs. The operators can incorporate restriction to the descent neighborhoods. For each target component, `approximation` requires that the desired germ be the germ of a Fourier transform of regular data. The field `extend` lifts those regular data to a member of `elliptic` with all other descents zero, and `regularTransfer` gives a preimage there in `source`. These are hypotheses. The module does not construct the neighborhoods, prove the analytic Fourier identities, or identify the subspaces with spaces of regular elliptic functions.

For a chosen component $i$, `transform` takes the source descents of $x$ to
\[
  \big(\gamma_B(i)^{-1}\gamma_A(y)\widehat{(\mathrm{down}\,x)_y}\big)_y.
\]
The image description and preservation give a lift $f$ in `source`. By expanding both descent formulas and applying Fourier compatibility term by term, `compare` shows that the germ of the $j$th descent of $Tf$ is the germ of the Fourier transform of the $j$th descent of $Tx$, multiplied by $\gamma_B(i)^{-1}\gamma_B(j)$. The coefficients in the descent sums commute with both scalars.

`one` applies this construction to the preimage of the extension of a regular approximant. The two factors cancel for $j=i$, and for every other $j$ the argument of the Fourier operator is zero. Finally `solve` sums the resulting source classes over $i$ to realize all prescribed germs of a member of `D.cuspidalTarget` at once. Equality of these germs still has to be related to matching on nearby regular rows.
