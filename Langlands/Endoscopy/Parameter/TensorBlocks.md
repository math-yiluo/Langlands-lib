# Block forms of associated L-parameters and of tensor products

These statements put the L-parameters entering the modified gamma factors of §7 into the block form required by `BlockGammaStatement`. They are written as conjugacy to an explicit block-diagonal matrix because the Library has no direct-sum operation on `LRep`.

## Blocks of an A-parameter

`arthurBlock τ a b` is the matrix of $\tau\boxtimes S_a\boxtimes S_b$ in the coordinates $(\mathrm{Fin}\,h\times\mathrm{Fin}\,a)\times\mathrm{Fin}\,b$. At $((w,x),y)$ its entry is the product of the entry of $\tau(w,1)$, the entry of $S_a$ at the Deligne coordinate $x$, and the entry of $S_b$ at the Arthur coordinate $y$. Here $S_n$ is `GlobalGL.arthurEntry n`, the Library's model of the $n$-dimensional irreducible representation of $\mathrm{SL}_2$. This is the same entry formula as `GlobalGL.TensorFormula`, so a parameter with that formula has this form with a single block.

## Associated L-parameters

`ArthurBlocksStatement`: suppose that $g\,\psi(t)\,g^{-1}$ is the block-diagonal sum of the blocks $\tau_i\boxtimes S_{a_i}\boxtimes S_{b_i}$, reindexed by $e$. Then $g$ conjugates the associated L-parameter $\phi_\psi$ (`associatedArtinRep`) to the block-diagonal sum, in the form of `blockFamily`, of the blocks

$$\tau_i\,|\cdot|_E^{(b_i-1-2j)/2}\boxtimes S_{a_i},\qquad 0\le j<b_i,$$

for some reindexing $e'$. The pairs $(i,j)$ are listed by an arbitrary enumeration $\sigma$ of $\Sigma_i\,\mathrm{Fin}\,b_i$. This is the decomposition $\phi_\psi=\bigoplus_i\bigoplus_{j}\tau_i|\cdot|_E^{(b_i-1-2j)/2}\boxtimes S_{a_i}$ of the L-parameter attached to an A-parameter (§1.5 of the source). The Arthur coordinate is evaluated at the diagonal matrix with entries $|w|_E^{\pm1/2}$, and $S_b$ takes that matrix to the diagonal matrix with entries $|w|_E^{(b-1-2j)/2}$.

## Tensor products

`TensorBlocksStatement`: suppose that $\phi$ is conjugate to the sum of blocks $\tau_{1,i}|\cdot|_E^{c_{1,i}/2}$ of Deligne length one, and $\chi$ to the sum of blocks $\tau_{2,j}|\cdot|_E^{c_{2,j}/2}\boxtimes S_{d_{2,j}}$. Then `tensorL φ χ` is conjugate to the sum, over the pairs $(i,j)$ listed by any enumeration $\sigma$ of $\mathrm{Fin}\,r_1\times\mathrm{Fin}\,r_2$, of

$$(\tau_{1,i}\otimes\tau_{2,j})\,|\cdot|_E^{(c_{1,i}+c_{2,j})/2}\boxtimes S_{d_{2,j}}.$$

The conjugating matrix and the reindexing are asserted to exist. The restriction to Deligne length one in the first factor avoids the Clebsch–Gordan decomposition of $S_a\otimes S_d$. That restriction is enough for the factors of §7, where the GL parameter has Deligne length one.

## Use

For the numerator of (⋆), apply `ArthurBlocksStatement` to the conjugated GL parameter and to $\psi_0$. Then apply `TensorBlocksStatement`, and then `BlockGammaStatement` and `SumGammaStatement`. The Weil factors of the resulting blocks are tensor products ${}^c\rho_{\mathrm{GL}}\otimes\rho_i$. `WeilSpectrumStatement` describes their Weil spectra.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. §1.5 defines $\phi_\psi$. Appendix A.1 (p. 137) computes gamma factors blockwise, and §§7.3–7.6 apply this to ${}^c\psi_{\mathrm{GL}}\otimes\psi_0$. The block-matrix formulation is internal to the Library.
