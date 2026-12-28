# Grouping the triples by the descended datum

`DescentTriplesStatement` connects the refined expansion of VII.5.1 to
the local sum used in VII.8.1. Its sources are Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.5.3,
pp. 817–818 and VII.5.9, pp. 832–833.

At a target pair \(p\), a `Triple` is a torus class together with a
normalized pair lying over \(p\) that satisfies the ellipticity and
outside level tests of `CentralizerData.auxiliary`. The `eligible`
predicate applies these tests to the stable class of the source pair.
`FiniteClasses` asks for finiteness of the eligible stable classes over
the target parameter for each underlying datum. From this and the
marking and chamber premises the assertion gives finite support for the
expansion and finiteness of the admissible pairs at each torus class.

For a supplied projection \(\pi\) of the triples to the indices of the
descended data, `J` is its actual fibre. The first distribution identity
is VII.5.3(1), with `partialSum` including the common inverse orders of
the target centralizer Weyl group and chamber stabilizer. An empty fibre
contributes zero.

`Rows` identifies the same global fibre with the indices of the transfer
factors for each relevant local profile. `Individual` is the last
display of p. 832 for one triple, with the original weighted map and
the factors of VII.5.1(5) on the left. The last two conclusions are
VII.5.9(2) for a fibre and its sum over the descended data. In particular
the common stable test is scaled by the sum of the transfer factors,
as required in `DescentUniform.Row.transfer`.

The projection of VII.5.2, the finiteness input, the identification of
indices, and the individual transfer and coefficient comparison remain
geometric and arithmetic inputs. The summation applies to any projection
and identifications satisfying the stated conditions.
