# Comparing dual cycles through a common quotient torus

`RelativeQuotientStatement` tests a change of a relative pairing on a torus $Q$ over a nonarchimedean local field of characteristic zero. Assume adjoint maps of complexes to the points of $Q$ and from its dual parameters, with the classical torus normalization. The dual map in degree zero must be a topological embedding. Suppose the geometric cycle projects to a rational point $d$ and the two dual cycles have continuous Weil components, equal second coordinates and pointwise quotient in the image of the dual map. That quotient lifts uniquely to a continuous cocycle $\delta$ of the dual of $Q$. The new dual cycle is the old one times the image of $(\delta,1)$, and the quotient of the pairing values is the character of $\delta$ at $d$.

`RelativeQuotient` uses the `TorusComplex` maps and `Natural` pairing law. The parameter action is the contragredient action on the complex points defined by the cocharacter lattice of $Q$ after base change to an algebraic closure. `extend` sends an affine $F$-point to its geometric point. The `classical` field identifies the toral pairing on cycles with the supplied torus pairing family, in the convention of Kottwitz and Shelstad (2012) §4.3.

In the relative third term the geometric point lies on a quotient of two tori by a central subgroup. A single $Q$ allows both variables to be retained when passing to a quotient on which the differential is trivial. The statement assumes the indicated maps, their adjointness and the image condition. It does not assert existence of these data for every endoscopic datum or require projection from the relative quotient to either individual torus.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–40 for the relative tori and two cycles, Appendix A.3 (A.3.13) p. 137 for the reduction to torus evaluation.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §4.3 p. 11 for the classical normalization of the pairing on torus points and parameters.
