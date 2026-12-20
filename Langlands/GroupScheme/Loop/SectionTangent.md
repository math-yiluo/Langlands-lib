# Lie vectors in the stabilizer of a section

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 3.5.4,
p. 45, the Kostant vector is viewed in the Lie algebra of its own
centralizer. Here the parameter $c$ can be defined on an arbitrary test
scheme $T$ and the section $\epsilon$ need not be a Kostant section.

`SectionTangent.ambient` maps a point of the stabilizer over $c$ to an
ambient group element on $T$. The base change equivalence for points and
the description of the range of `fibreInclusion` identify the image with
the elements fixing $\epsilon(c)$. For a separated action space the
inclusion is a closed immersion and the map on points is injective.

`differential` makes the same construction on the identity kernel of the
dual-number thickening. It commutes with change of test. Suppose the
action space has a Lie chart in which the infinitesimal element defined
by any vector fixes that vector. Then `exists_lift` lifts the element
of the ambient Lie algebra defined by $\epsilon(c)$ to the stabilizer Lie
algebra. Its value at zero is the identity by injectivity of the ambient
map.
