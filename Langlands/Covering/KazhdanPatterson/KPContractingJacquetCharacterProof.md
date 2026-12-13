# Character comparison on contracting block translates

`kpContractingJacquetCharacter` proves `KPContractingJacquetCharacterStatement`.
Let \(y_j=z^jx\) be the translated Levi tuple of the statement and let
\(h(y_j)\) be its positive linear half modulus. The common input is
`BlockProjection.eventually_character` from `ContractingBlocks`, which
descends a supplied ambient distribution value to ordinary Jacquet
coinvariants for all sufficiently large \(j\). Its proof uses the compressed
trace and local test function arguments of `ContractingTrace`. This approach
uses the existence of the given local values directly. Regularity of the
blocks and characteristic zero require no separate step in the argument.

## Linear comparison

Use the identity projection and `BlockProjection.linear_basis`. The open
kernel of the block modulus allows `isAdmissible_action_of_normalizedJacquetOf`
to transfer admissibility to the ordinary action on the Levi subgroup.
If the supplied normalized value at \(y_j\) is \(d\), then
`hasCharacterValue_action_of_normalizedJacquetOf` gives \(h(y_j)d\) on
that subgroup at the embedded point. The descended ambient value \(b\)
is a value of the same action there, so uniqueness gives \(b=h(y_j)d\).

## Covered comparison

The canonical splittings of the upper and opposite radicals give continuous
group equivalences with their lifted images. Their inverses agree with the
covering projection. The central contraction and opposite basis come from
`kpCover_hasOppositeIwahoriContractionBasis`. The forward basis gives
admissibility of the ordinary Jacquet action by
`Jacquet.isAdmissible_action_of_iwahoriContraction`. For every lift \(m\)
of the translated point the ordinary action therefore has character value
\(b\) whenever the ambient representation has that value at \(m\), once
\(j\) exceeds the uniform bound.

The lemma `modulus` transports conjugation by \(m\) through the upper
radical equivalence. Invariance of `mulEquivHaarChar` under this transport
identifies the Haar modulus with the linear one, which
`Parabolic.localFieldGeneralLinearModulusCompatibility` evaluates at the
embedded tuple. The Levi projection of that embedding is \(y_j\).

Finally `normalize` uses `Jacquet.Localization.trivialEquiv` to transport
admissibility and the local value to localization with trivial radical
character. Twisting by the inverse half modulus preserves admissibility and
multiplies the value by \(h(y_j)^{-1}\). This twisted localization is the
underlying representation of the normalized genuine Jacquet functor. The
proof constructs its local value without assuming a character function on
the covered Levi.
