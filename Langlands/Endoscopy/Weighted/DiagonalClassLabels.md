# Global class labels for the original chamber product

Fix a finite diagonal lift $U$, a tuple of sections representing the
distinguished parameter, a transverse branch list and the auxiliary local
inputs. Use the degree kernel of $U$ as the common additive group and
`U.classCharacter` as the character.

For a single branch factor, `branchClassMap` applies `branchClass` and
`eval_branchClass` to the parameter of this factor. The identification of
its invariant point is `Branch.localFactor_represents`.
`classMap_nonempty` checks membership in the list of factors. The first
factor comes from the split branch, where the discriminant order is zero.
Every other factor comes from a closed branch in the exceptional list,
with the required order bound by transversality. In each case the single
branch construction supplies a class map.

For normalized distinguished models, `originalClassLabels` uses the
distinguished class map and chooses a compatible class map for each
auxiliary factor using this existence result. It then applies
`LocalData.LocalFactor.originalProducts` to the original row of the
chamber product. The product invariant is a sum, so evaluation by the
additive character multiplies the individual class weights. The density
factor is the distinguished half-density times the product of the auxiliary
half-densities. The construction asserts compatibility of coefficients
and factors. It gives no uniqueness of invariants from their character
values.
