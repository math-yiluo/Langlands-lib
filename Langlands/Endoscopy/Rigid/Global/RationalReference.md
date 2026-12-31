# Rigid local values at a rational reference pair

This is the reference-pair step in the proof of Proposition 4.4.1 of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018). The local convention is (5.1) of *Rigid inner forms of real and p-adic groups* (2016).

Fix a coherent family of twists, a global refinement construction with a common simply connected lift, and a matched pair of tori. Let $t$ be a rational point of the endoscopic torus and $x$ a rational point of the inner form. Write $\gamma$ and $\delta^*$ for the endoscopic and quasi-split images of $t$. Suppose the geometric centralizer of $\delta^*$ is contained in the chosen torus and $\delta^*$ is geometrically conjugate to $x$ through the inner twist.

At each place `FactorInput` supplies pinnings and a lattice homomorphism making the completed torus map admissible, together with a complex function $\Delta_v$ on the endoscopic and quasi-split groups. Its `eval` is $\Delta_v(\gamma,\delta^*)$ on the completed sections. `IsValue` applies `IsRigidFactorValue` at $(\gamma,x)$ for the indicated local refinement and the localized twist. `correctionAt` is the simply connected pairing for the very same local choices.

Assume covering of finite quotients by the chosen embeddings and the localization law for a global torus family. If the quasi-split evaluations are one almost everywhere, `rationalReference_product` constructs a single family $f_v$ such that

* for every local central adjustment and factorization there is a local rigid value $z$ with $f_v=\langle z_{\mathrm{sc},v},\dot y'_v\rangle z$,
* $f_v=1$ almost everywhere and $\prod_v f_v=\prod_v\Delta_v(\gamma,\delta^*)$.

The proof chooses one global reference lift by `referenceLift_nonempty`. `TorusMatch.referenceAtPlace` supplies all local reference points. `FactorInput.isValue_reference` identifies the explicit formula as a value of the local factor on those points. After choosing an initial local adjustment and factorization at each place, `correctedReferenceValue_product` gives the product identity and `correctedReferenceValue_congr` allows each place to use any other adjustment and factorization.

The function $\Delta_v$ is an input. No uniqueness of rigid values for an arbitrary function is claimed. The theorem concerns a matched rational pair and leaves the quasi-split normalization and the extension to arbitrary adelic arguments separate.
