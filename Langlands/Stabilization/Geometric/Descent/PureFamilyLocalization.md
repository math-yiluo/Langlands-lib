# Localization of a pure family from matching representatives

Let \(K/F\) be a field extension in characteristic zero. Fix a
[map of closures](../LocalProduct.md) \(c\) and form the component over
\(K\) by base change of all the structure maps of a component \(A\)
over \(F\). A simply connected cocycle \(q\) on the new component
`Matches` a cocycle \(p\) on \(A\) when, after forgetting the extension
of the ground field,
\[
  q(\sigma)=c_{\rm embed}^*p(c_{\rm res}(\sigma)).
\]
The equality concerns the cocycle values themselves.

## Descent of a comparison

Given pure charts \(C,D\) for \(p,q\), use the local chart \(D\) and the
inverse of \(C\) to map from the local form to the base change of the
global form over the algebraic closure of \(K\). The commutation law
in `ClosureMap` and the matching condition identify the conjugating
elements in their two transition laws. Thus the comparison is Galois
invariant. [`LocalGroupIso.galoisDescendIso`](../../../GroupScheme/Descent/LocalGaloisInvariant.md)
descends it to \(K\). Its inverse is the required isomorphism in
`ComponentLocalization`. When the two covering maps are invertible,
functoriality of the derived subgroup gives the comparison for the
covers. `exists_comparison` gives the resulting component localization
with its compatibility `Compares` on all test points.

## From individual charts to frames

Assume the projection of \(A\) from its simply connected group is an
inclusion exhibiting the derived subgroup. Compatibility of the
ambient charts implies the analogous identity for their lifts by
cancellation of this monomorphism. One can now compare the relative
cochains by applying the first chart on covers and using the quotient
of the two matched cocycles. The relative ambient isomorphisms agree
because each individual chart commutes with the specified comparison.

`localization` takes two [pure families](PureFamily.md), a map of their
indices, [changes of the global representatives](PureFamilyChange.md),
and component localizations comparing the resulting charts. The changed
frame lies in the original class. The two preceding identities therefore
give the compatibility field of a localization with the specified map of
closures. This construction also works when several global components
have the same local index. The existence of matching changes of
representatives is a separate arithmetic condition.
