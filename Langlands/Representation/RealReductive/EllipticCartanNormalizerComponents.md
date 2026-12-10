# Components of the elliptic Cartan normalizer

`cartanNormalizerComponentMap` projects the normalizer of a Cartan subgroup in the zero group to the group of connected components.

For a group of inner type (`R.IsInnerType`) and an elliptic Cartan, choose a regular element \(X\) in the intersection of the Cartan subalgebra with the zero Lie algebra. The lemma `isCompactCartan_zeroCartanSubalgebra` puts \(X\) in the compact Lie subalgebra. Each component of the zero group meets the maximal compact subgroup in a nonempty compact set. On that set, maximize the trace pairing of \(\operatorname{Ad}(k)X\) with \(X\). Vary \(k\) by left multiplication by the exponential of a compact Lie algebra element. The variation stays in the same component. Taking the derivative in the direction \([\operatorname{Ad}(k)X,X]\) and using the definiteness of the trace form on the compact Lie subalgebra gives \([\operatorname{Ad}(k)X,X]=0\).

The centralizer of \(X\) is the given Cartan subalgebra, so \(\operatorname{Ad}(k)X\) lies in it. The Cartan subalgebra is abelian, and the centralizer of \(\operatorname{Ad}(k)X\) is the conjugate Cartan of the same dimension. The two Cartans therefore coincide, which puts \(k\) in the Cartan subgroup normalizer.
