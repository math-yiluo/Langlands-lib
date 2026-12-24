# The ambient twisted comparison for a repeated critical parameter

`CriticalRow.ambientImage` includes the global homomorphism of a simple datum in the ambient matrix group and uses the trivial action of the Arthur factor. Take the linear parameter $\phi$ of the same assembled critical row. `CriticalTwistStatement` uses the twisted balance, sigma, fibre, Hecke splitting and level comparison results with their listed prerequisites.

Assume the ambient cocycle is trivial along the Weil projection of the homomorphism, the square of the twisting matrix lies in the dual group, and the ambient parameter centralizer is reductive and connected. Then the twisted centralizer is nonempty and admits a twisted barred realization. Every such realization admits Weyl data and a system of elliptic representatives.

For given `TwistedValues` and predictions on the simple data, suppose the linear labels classify the indicated automorphic model. Assume specialization on matching tests, the level and class expansions at the radius of $\phi$, and the following individual level inputs.

* Each ambient test comes from a level with the radius conditions. Each nonzero main term there has the class of a linear parameter with no repeated blocks. This support hypothesis is imposed on all labels of that test. The proper traces have `RegularAt` data on the joint fibre of $\phi$.
* For each matching family the predicted terms have `EllipticAt` data on the support of that family. The two sets of data use one lift, factor two and the same sign.

The conclusion gives `TwistedBalance.Expansion` with the supplied value function and scale equal to half the sign, and `Balanced` for the given predictions. In particular the vanishing of the main sum on the chosen fibre is derived. The support hypothesis, the ambient centralizer conditions and the individual term data remain inputs.

## Mathematical origin

This combines the defining endoscopic cocycle relation, the multiplicities in `WeakAssembly`, the main and proper splitting in `HeckeSplit`, and the twisted part of `LevelComparison` with `TwistedBalance`. The restricted comparison and the role of the linear and stable terms are motivated by the following passages.

* J. Arthur, *The Endoscopic Classification of Representations*, §§4.3–4.4 pp. 185–198 and §5.2 pp. 263–265, especially (5.2.5)–(5.2.6), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §§5.5–5.6 pp. 117–129 and §6.2 pp. 160–162, especially (6.2.3), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
