# Comparison cochains on the determinant-power Levi

Kaplan, Lapid and Zou identify the restriction of the ambient cover to the
determinant-power Levi with the central product of the corresponding
determinant-power subgroups of the block covers. Their identification in §4.2
uses the block cocycle and commutator formulas in (4.3a) and (4.3d). The
Library's cocycle formulation uses a cochain to compare the block model with the
ambient cover. The quotient map over the determinant-power Levi is independent
of that cochain.

`comparisonCochainRatio` divides two comparison cochains pointwise. Dividing
their compatibility equations cancels the two cocycles and proves that the
ratio is a homomorphism on the ordinary Levi. Suppose the coefficients have
exponent dividing `e` and the field element `e` is nonzero. Any character of
an individual linear block into the coefficients kills its special linear
subgroup. Indeed, each Steinberg root generator at parameter `t` is an `e`-th
power of the generator at parameter `t / e`. The Steinberg presentation and
its surjection onto the special linear group give the vanishing on the whole
special linear subgroup. This covers the block of size one as well.

A block matrix with determinant `a ^ e` differs from the `e`-th power of the
diagonal matrix with entries `a, 1, …, 1` by a matrix of determinant one.
The character therefore kills the matrix. The block inclusions determine a
homomorphism from the finite product, so the ratio of the two comparison
cochains is trivial on the entire determinant-power Levi.

`comparisonCochain_eq_on_blockPower` gives pointwise equality on this subgroup.
`restrictedBlockPowerMapData_eq`, `blockPowerAmbientEquiv_eq` and
`localAmbientPowerPresentation_eq` transport the equality through the
restricted map data, the equivalence with the ambient preimage and the product
presentation for the individual block preimages. For a nonarchimedean local
field with the supplied local splittings, `coveredLeviPowerTensor_eq` gives
equality of the resulting genuine smooth tensors formed from a fixed family of
determinant-power block actions.

## Reference

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Representation Theory 27 (2023), §§4.1–4.2, pp. 1062–1065.
