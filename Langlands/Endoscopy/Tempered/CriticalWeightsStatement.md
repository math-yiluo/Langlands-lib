# Critical coefficients in the prescribed determinant coordinates

`CriticalWeightsStatement` specializes the component and coefficient calculations to a `CriticalRow.Realization` and a `Selection`. It takes the standard row, barred weight and supporting coefficient and component results, a simple twist for the same global datum, and a homomorphism $\rho$ reading the selected determinants. It applies to every barred realization of that parameter.

The determinant homomorphism $\rho$ is unique. Any two identifications of the component presentation that agree with $\rho$ on raw vectors coincide. For each admissible unitary labeling there is a unique `ReadsLabels` equivalence. Its inverse reads the unitary coordinates on all centralizer elements.

In the regular case some positive rational coefficient satisfies `HasBarredWeight`, the pointwise identity supported on the elliptic subset. When the outer group is trivial and a unitary labeling places the $q$ doubled blocks first among $r$ indices, the coefficient is $2^{-(q+r-t(q,r)+1)}$ with `tIndex q r` for $t(q,r)$, and the elliptic subset is exactly the image of `ell1 q r` under the prescribed equivalence.

For a single regular plane, assuming the packet table presents the key and `InnerLifts` holds, there are two components, a unique elliptic one and coefficient $1/8$. For a rank-one block with `InnerLifts` and connected centralizer, the component group is subsingleton, every component is elliptic and the coefficient is $-1/8$. The rank-one hypotheses are explicit and apply independently of the regular calculation.

## Mathematical origin

The specialization uses `BarredWeightsStatement` for the numerical formulas and `CriticalComponentsStatement` for the elliptic subset. The uniqueness arguments and the determinant constraint on a single plane come from the component presentation and `StandardRowStatement`.

* J. Arthur, *The Endoscopic Classification of Representations*, §5.2 pp. 264–268, (5.2.7)–(5.2.14), and §6.4 pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §6.2 pp. 160–163, (6.2.1)–(6.2.2) and (6.2.6)–(6.2.14), and §7.4 pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
