# Discrete range at a fixed simple target

`DiscreteRangeStatement` separates three cases for an ambient `LinearParameters A N`. The field, embedding, type function and target stay fixed throughout the family. Self-duality means invariance of the multiset under `dualBlock`. It allows both a repeated self-dual block and a pair of different blocks exchanged by duality.

* `Source.Admissible` asks for a `Presentation` by `Blocks` with degree $N$ and image exactly the given parameter under `Classification.Late.CuspidalEmbedding.parameter`. This uses the same map as `LateHeckeFibreStatement`. The blocks form a nonempty finite set of actual unitary cuspidal classes fixed by the appropriate duality, with positive Arthur lengths. The test `Target.Fits` is imposed on these pairs.
* `Source.Proper` requires a nonelliptic sum with a nonempty multiset of GL blocks and its dual removed, leaving the image of a finite set passing `Fits`. The residual set may be empty. In particular, two copies of the same fixed block can be removed together. This is a test on the linear labels. Realizing a Levi expansion is separate.
* `Source.Absent` is the rest, including elliptic parameters that fail the group or embedding test. It also catches any failure of the supplied realization to cover a required label. Vanishing of such a fibre needs spectral input.

The statement asks that a discrete presentation be unique, imply `GlobalGL.Elliptic` and give positive multiplicity, that these cases cover the domain with the proper and discrete cases disjoint, and that a repetition or nonfixed block rule out admissibility. Uniqueness is for the embedded block set, independent of a choice of witnesses for its determinant. No uniqueness of the removed multiset is asserted.

## Group tests

The ordinary involution is the identity on the base field. In `Target.oddSO` the dual group is symplectic in even degree and the tensor type must be $-1$. For `Target.sp` and `Target.evenSO` the dual is special orthogonal in odd and even degree respectively. The type is $+1$ and the prescribed quadratic or trivial character $\eta$ must equal $\prod_i\omega_{\mu_i}^{d_i}$, witnessed by central characters on representatives of the actual classes. In degree two the orthogonal character must be nontrivial. In odd degree it records the embedding. In `Target.mok`, `Unitary.Datum` supplies the quadratic field, its nontrivial involution, $\kappa$ and $\chi_\kappa$. The required GL type is $\kappa(-1)^{N-1}$.

In all four cases a block $\mu_i[d_i]$ has type `seed`$(\mu_i)(-1)^{d_i-1}$. Realizing `seed` as the correct cuspidal type and `j` as the actual Hecke labeling for that embedding are inputs to the interpretation. The declarations use only signed values and an injective dual-fixed labeling. They do not prove the seed theorems or identify an adelic group from its dimension. The ambient Hecke parameter supplies positivity of $N$ in applications.

`Target.outer` singles out even special orthogonal groups. `Target.connected` indicates use of determinant-one signs in the two orthogonal duals. The copy formula uses two exactly in the outer case when every **total** degree $m_i d_i$ is even. It gives one otherwise. Its application is restricted to admissible parameters, independent of the number of selected occurrences.

## Sources and derivation

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`, §1.2 pp. 11–12, §1.4 pp. 33–35 (1.4.7)–(1.4.9), §1.5 p. 46 Theorem 1.5.2 and the paragraph after (1.5.5).
* C. P. Mok, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, §2.3 p. 17, §2.4 pp. 23–27 Definitions 2.4.5 and 2.4.7, (2.4.8) and Remark 2.4.9, §2.5 pp. 33–35 Theorem 2.5.2.

The partition is a derived formulation of the distinction between elliptic block sums, paired contributions and labels outside the chosen range. For Mok the residual test uses parity on each remaining block, as in Definition 2.4.7. No sufficiency claim is based on a count of opposite-parity indices.
