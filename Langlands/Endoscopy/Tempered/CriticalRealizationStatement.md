# Realizing the global parameter and tests of a critical row

`CriticalRealizationStatement` constructs the data used by `CriticalRow.GlobalData` from a matrix homomorphism into the embedded L-group of a specified simple datum and the auxiliary data in `CriticalRow.Realization`. The Hecke system has the field, extension, cuspidal classes and degree of the row. The homomorphism `ξ` takes values in the group of `J.datum e.val`. Its Weil projection and matrix part define `genericImage`, with the Arthur factor acting trivially.

## What is supplied

* A lift `p` of the seed in the restricted trace setting and an isomorphism from its centralizer to the matrix centralizer. The latter is reductive with finite centre. Regular rows have line and plane coordinates `PlaneBlocks`. Exceptional rows have a determinant homomorphism with its kernel, scalar and surjectivity conditions.
* An adjoint decomposition and local root values with finite multiplicative support on each of its factors.
* The place and local group identifications `PurePlaces` for the row's simultaneous family, together with membership in the Hecke slice spaces and restrictedness of the complementary products. The Hecke datum is separated at the distinguished finite place and all infinite places, with maximal compact subgroup at infinity.

A formal sum of cuspidal classes alone supplies neither `ξ` nor these identifications. The link to `p` here is the equality of its standard class with the seed and the centralizer isomorphism. The theorem does not assert that these conditions characterize a parameter by its unramified classes. Applying it to a globalization requires the actual representative and its compatibility with those classes.

## What is obtained

The statement takes the kernel, plane block, component, slice and test implications, together with the indicated product, sign and sigma results. It produces finiteness of the centre in the trace setting and a `Selection` with the determinant coordinates, rotations in the regular case, finite abelian component group, finite splitting and archimedean enumeration. `Selection.data` uses the central quotient construction of `SigmaApplication` and can be evaluated at **any** archimedean index. Thus the member, adjoint data, lifts of tests and component coordinates stay fixed when the place is selected.

For every index the parameter is generic, its Hecke tests split at that place and the component forms satisfy `Identities`. At one tested index, and at all tested indices for Mok, the kernel test holds and the stated coordinate compatibility implies the kernel condition on a critical place. The result leaves the construction of the two global comparisons on these forms separate.

## Mathematical origin

This is a derived specialization of the global component and slice constructions to the tested places of the early comparison. The matrix and component conventions, kernel tests and globalization are drawn from the following sources.

* J. Arthur, *The Endoscopic Classification of Representations*, §1.4 pp. 32, 35 (1.4.8), §4.1 pp. 168–169, Assumption 5.4.1(c) p. 285 and §6.4 pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §3.4 p. 74 (3.4.14)–(3.4.16), §5.1 pp. 101–103, Assumption 6.4.1(c) p. 178 and §7.4 pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
