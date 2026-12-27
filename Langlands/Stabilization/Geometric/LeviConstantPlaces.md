# A componentwise criterion for realizing the Levi restriction

Arthur, *A stable trace formula I*, §1, (1.7), pairs restriction with
induction of invariant distributions. The adjoint (1.9) is used in §2,
(2.8). `LeviConstantPlacesStatement` reduces the identification of the
component representatives in `UnipotentOriginalPlaces` to pairings of
this form. It assumes the support, smoothness, compact type and Hecke
assembly statements for the integral and the radical cells input.

Use the product data `PlaceIntegral` at the original places. The ambient
test space is contained in the indicated Hecke space and the source test
space equals its indicated Hecke space. On each component the compact
averaging group must contain both the target compact at infinity and the
image of the source compact at infinity. Then `CompatibleAt` holds, since
the archimedean part of the product compact is itself compact and the
target compact is maximal at infinity.

The local index map is bijective here. The set of places contains all
infinite places, so `GlobalKGroup.oneToOne` gives injectivity, and
`GlobalKGroup.onto` gives surjectivity. One gets a unique linear map
$C$ to source Hecke tests with the prescribed integrals on all components.
`AdjointIdentity` asks that for every invariant source basis index $b$
and every ambient test $f$,
$$
 \sum_q (\operatorname{ind}_{\Gamma}(b,q))(f)= (C f)_M(b),
$$
where $q$ runs over ambient stable parts. The sum is finite by the
induction data. This includes nonorbital basis vectors.

`PlaceIntegral.Realizes` requires a representative in the specified
constant-term relation for each global source index $i$ and test $f$ with
the integral's values on the corresponding component. It implies the
pairing identities because each invariant basis vector is supported over
its semisimple class in a single component.

`SaturatedConstantTerm` means that replacing a representative by any
source test with the same invariant values preserves membership in the
relation. Under this assumption the identities imply that $C f$ itself
is a representative for every $f$. Such a common representative always
gives realization. The pairing identities and the existence of compact
choices with the required containments remain separate mathematical
conditions.
