# Iterated relative Frobenius on the base change of a model

`AbelianScheme.baseChangeIterateIso` identifies successive base
changes of a model with its pullback along the composite base map.
On the projection to the model, `relativeFrobeniusIterate_fst`
computes the composite of the relative Frobenius maps by the
absolute iterate. The proof uses the first projection of relative
Frobenius and its naturality as a map of schemes.

If the model lies over a finite field and the exponent of the
composite is a multiple of the degree of that field over its prime
field, the composite base map agrees with the original one.
`relativeFrobeniusIterate_comp_fixedIso` identifies the resulting
closed relative Frobenius iterate with the pullback of the
corresponding power of genuine Frobenius.

`exists_virtualFrobeniusP_pow_factor` therefore writes the power
of virtual Frobenius as genuine Frobenius to the matching power,
followed by a prime-local automorphism of the base-changed model.
This is the factorization used to compare the \(p\)-adic absolute
values in Kottwitz, *Points on some Shimura varieties over finite
fields*, §10, Lemmas 10.6–10.7, pp. 405–406.
[Published article](https://doi.org/10.2307/2152772)
