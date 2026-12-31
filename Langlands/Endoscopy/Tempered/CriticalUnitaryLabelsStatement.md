# Unitary cuspidal labels for the critical comparison

`CriticalUnitaryLabelsStatement` relates two inputs to the general linear calculation. The normalized main action uses `CuspidalPolynomials` in `CriticalSatakeStatement`. The uniqueness of the block sum uses the family of all rational norm twists in `HeckeEulerBlocks.Twists`. The statement derives both from data on individual unshifted classes.

Fix a Hecke parameter \(\Phi\) of standard degree \(N\) over \(K/F\), with compact additive adele quotient of \(K\). `UnitaryLabels` gives each label of positive rank \(m\) a cuspidal operator realization of \(\mathrm{GL}_m\) over \(K\) with unitary central character. The Lean rank index is \(m-1\). Distinct labels give distinct positive-rank isomorphism classes. In ranks dividing \(N\) these labels exhaust the classes with unitary central character. Each realization comes with a spectral presentation. At almost all places outside its exceptional set, its label is unramified and the characteristic polynomial of the label's Weil Frobenius is the product of \(X-u\) over the spectrum of that presentation, with multiplicities.

The conclusions are as follows.

* For any unitary Hecke character \(\chi\) of \(K\), `CuspidalPolynomials` holds for the normalization by the finite uniformizer values of \(\chi\). This includes every presentation of each cuspidal realization trivial on the split centre in the required ranks.
* There is an injection from pairs consisting of a label and a rational shift into the positive-rank cuspidal classes, with rank, attached systems and Euler polynomials as specified in `HeckeEulerBlocks.Twists`.
* If `CuspidalEulerConstituentRecoveryAt` holds over \(K\) for the indicated universes, then \(\Phi\) is rigid. This last implication uses `HeckeEulerBlocks.Twists.rigid`.

This is an internal reduction. The unshifted labeling and the Euler constituent recovery theorem remain separate hypotheses.
