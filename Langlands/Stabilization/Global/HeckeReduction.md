# The preliminary comparison on a simple group

`HeckeReductionStatement` gives the first two identities in the proof of Arthur, *The endoscopic classification of representations*, Proposition 3.4.1, pp. 149–150, (3.4.8)–(3.4.9). The unitary counterparts are Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Proposition 4.3.4, pp. 95–96, (4.3.19)–(4.3.21). See `HeckeComparison` for the numbering of the underlying comparison lemma.

Fix the data `G` of `HeckeSimple` and write $q$ for the map of Hecke classes from the chosen embedding. The ambient degree is $N$. The data are used at one radius $t$, in applications nonnegative.

## Proper endoscopy

`G.ProperSystem R t` starts with the ordinary stabilization of $I_t-L_t$ after removing the trivial datum with coefficient one, where $L_t$ is the stable term. The ordinary stabilization and endoscopy programmes supply the total identity, transfer and the level conditions. The expansions are those of `HeckeComparison`. The first conclusion is `ClassIdentity` for the difference of the given class expansions after regrouping by $q$. It is independent of the induction hypothesis.

For the remaining data, the product formula for stable distributions on decomposable functions, linearity and the standard embedding must give `product`. This input asks that a nonzero symmetric component on a proper product give two nonzero stable factors with the local block formulas of `ProductSource`. The embedding into the ambient group is the composite with the transfer of that product. `symmetric` asks for a symmetric transfer of a symmetric test on the original group.

Suppose `R.Below N` and separation in the ambient standard coordinates hold. Fix $c$ with $(t,c)$ outside the simultaneous parameter image. The second conclusion gives zero for each of those proper components on symmetric tests and hence

$$I_{t,c}(f)=S_{t,c}(f)$$

on the symmetric subspace. The comparison uses the sum over the entire fibre of $q$.

## Proper Levi subgroups

`G.SpectralSystem R t O` refers to the same $I_t$ as the proper endoscopic system `O`. It uses the ordinary normalization with trivial height space, the discrete partition on `G.D`, trace class on its components, and the fixed-radius expansion with `HeckeLevi` at every admissible level. The trace formula and classification programmes supply the spectral inputs and the factorization of nonempty proper selections through `HeckeLevi.Sources`.

The last conclusion gives empty proper selections throughout the joint fibre. `G.Reduced t c` identifies $I_{t,c}$ on **all** tests with the trace of the integrated action compressed to the closed span of `G.D.parts q t c`. It also gives the two joint summation formulas of `AtLevels` and the preceding equality on symmetric tests. This leaves open whether the resulting discrete trace is zero. That question requires the twisted comparison and vanishing of coefficients at the same degree.
