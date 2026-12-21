# Weyl action on twisted Levi orbital classes

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.3.1, p. 57, use the action of the Weyl quotient on the Levi
orbital space and observe that the image of the constant term is fixed.
`SourceLevi.weylAction` realizes the action for the
[rational normalizer](RationalNormalizer.md) in characteristic zero.
It assumes coherent neutral measures on the ambient space and the
measure comparisons on common regular rows in `SourceLevi`.

The proof of `finiteWeyl` uses the split component of the Levi. By
[algebraic restriction](NormalizerRegular.md), each normalizer element
acts by an algebraic automorphism of the Levi. This automorphism preserves
the split component. Map a representative of each Weyl class to its action
on the character lattice of that torus. The image is finite by
`splitTorusWeylImageFinite`. If two representatives give the same action,
their quotient centralizes the split component by `IsSplitTorus.weylAction_ker`.
Its centralizer in the ambient group is exactly the given Levi by
`leviSplitComponentCentralizer`, so the Weyl classes agree.

Next, `groupMap_haar` proves preservation of the chosen Levi Haar
measure. The Haar scaling factor of the continuous group automorphism
defines a multiplicative character on the normalizer. On the embedded
Levi, the automorphism is inner. Right invariance follows from
`HarishChandraSchwartz.rationalHaar_isMulRightInvariant` for the
connected reductive Levi, so the character is trivial there. It therefore
factors through the finite Weyl group and takes only the value one, as
each nonnegative real value has a positive power equal to one.

For each representative, `normalizerChart` uses its inverse to
upgrade [preservation of the common regular locus](NormalizerRegular.md)
to a permutation. This
supplies all data for the [weighted action](Normalizer.md) of the
normalizer. For Levi elements, `Normalizer.inner_eval` uses the common
measure comparisons on both sides of ambient conjugacy to obtain the
inverse character law on the common regular rows. The weight cancels
and Levi separation gives triviality on the orbital quotient. This yields
the Weyl action without imposing a separate coherence hypothesis on
the other regular rows in the Levi.
The theorem `weylAction_range` identifies the images of the two actions using
surjectivity of the quotient map. Under `DescentLaws`, `weylAction_constant` proves
that all Weyl elements fix every constant term by lifting each element to
the normalizer.
