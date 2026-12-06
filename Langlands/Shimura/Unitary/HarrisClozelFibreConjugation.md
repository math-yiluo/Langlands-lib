# Twisted conjugation inside a regular twisted norm fibre

Clozel (1991, §4.3, pp. 122–125, (4.9)–(4.14) and Lemma 4.5) groups the twisted orbital integrals on the full adelic division group by local stable norm classes in the quasi-split unitary group. This motivates a representative comparison on the norm-one subgroup of the Harris division group, which is derived here and is not in Clozel's text. The module fixes the exact extended twisted norm of a rational unit and proves that the embedded twisted centralizers agree on that fibre. Twisted conjugation carrying one point of the fibre to another preserves twisted orbital integrals for the transported compatible quotient measure.

## Carrying measures along equalities of subgroups

For an equality `h : H' = H` of subgroups, `transportOrbitSubgroupMeasure h` and `transportOrbitQuotientMeasure h` carry measures on `H` and on `LeftQuotient H` to `H'` and `LeftQuotient H'`. Carrying a measure keeps Haar measures (`transportOrbitSubgroupMeasure_isHaarMeasure`), regularity (`transportOrbitSubgroupMeasure_regular`) and right invariance (`transportOrbitSubgroupMeasure_isMulRightInvariant`). If `ν` is compatible with an ambient measure `μG` and `μ`, the carried measures are compatible with `μG` (`isCompatible_transportOrbitMeasures`). Carrying a quotient measure along two equalities is carrying it along their composite (`transportOrbitQuotientMeasure_trans`).

## Generic statement

`twistedOrbitalIntegral_twistedConj_eq_of_commute` works in a locally compact Hausdorff topological group `G` with a homomorphism `θ`. Let `x, g ∈ G` and write `C` for the twisted centralizer of `x`. Assume:

- the twisted centralizer of `twistedConj θ g x = g⁻¹ * x * θ g` is `C`, as an embedded subgroup;
- `g⁻¹ * c * g = c` for every `c ∈ C`;
- `C` is closed.

Let `μC` be a Haar measure on `C`, regular and right invariant, and let `ν` be a quotient measure compatible with `μC` and a left-invariant measure `μG`. Then the twisted orbital integral of any `f` at `twistedConj θ g x`, for `ν` carried along the centralizer equality by `transportOrbitQuotientMeasure`, is its twisted orbital integral at `x` for `ν`.

The proof uses `isCompatible_twistedQuotientConj` and `twistedOrbitalIntegral_twistedQuotientConj`, which describe conjugation by `g` with the conjugated centralizer measure and the pushed-forward quotient measure. Since `g` commutes with `C`, conjugation by `g` is the identity on underlying points, so the conjugated centralizer measure is the measure carried by `transportOrbitSubgroupMeasure`. Two quotient measures compatible with the same pair of measures agree, by `IsCompatible.eq_smul_of_subgroup_smul` with factor one.

## The norm-one division group

Fix a unit `δ` of the central division algebra `A` over `F` whose twisted norm is regular. `Nd` is the norm-one subgroup of the adelic division group, with the twist `θN` restricted from Clozel's involution. A norm-one point `x` lies in the fibre of `δ` when the twisted norm of its real-base tensor coordinate `divisionAdelicTensorUnitsEquiv x` equals the twisted norm `N₀` of `δ` extended to the adeles of the real base field `E`.

- `divisionNormOneFibreCentralizer D δ` is the subgroup of norm-one points whose tensor coordinates lie in the twisted centralizer of the extended `δ`. By `divisionNormOne_twistedCentralizer_eq_fibreCentralizer`, it is the twisted centralizer of every norm-one point of the fibre. Hence `divisionNormOne_twistedCentralizer_eq_of_twistedNorm_eq`: two points of the fibre have the same embedded twisted centralizer. The proof applies `twistedCentralizer_eq_of_sameRegularNorm_baseChange`.
- `commute_of_commute_baseChangeRegularNorm`: two adelic units of `Adeles E ⊗[E] A` that commute with `N₀` commute with each other. The units commuting with `N₀` are the units of the scalar extension of the norm centralizer of `δ`. This extension is isomorphic to a tensor product of the field `normCentralizer δ` with a commutative algebra, by `regularNormTensorTowerEquiv` and `normCentralizerBaseChangeEquiv`, so it is commutative.
- `divisionNormOne_conj_eq_of_mem_twistedCentralizer`: if `x` and `twistedConj θN g x` both lie in the fibre, then `g` commutes with the twisted centralizer of `x`. By `twistedNorm_twistedConj` the twisted norm of `twistedConj θN g x` is `g⁻¹ N₀ g`, so `g` commutes with `N₀`. Each element of the twisted centralizer also commutes with `N₀`, and the previous statement applies.
- `isClosed_divisionNormOneTwistedCentralizer`: twisted centralizers in `Nd` are closed, since the twist is continuous.
- `divisionNormOne_twistedOrbitalIntegral_twistedConj_eq` combines these with the generic statement. If `x` and `twistedConj θN g x` lie in the fibre of `δ`, the twisted orbital integrals of any `f` at the two points agree. The quotient measure at `twistedConj θN g x` is the one at `x`, carried along the centralizer equality.
