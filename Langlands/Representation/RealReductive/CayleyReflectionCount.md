# Counting the split actions of reflection products

For a relative coroot family $F$, inducing representation $\rho$ and compact
Cartan character $\chi$, `reflectionActions` consists of the distinct linear
maps on the split part induced by compact normalizer representatives $g$ that

* act on the Cartan by a product of the family's reflections,
* preserve $\chi$ on the compact Cartan part, and
* use only indices satisfying `HasParityAt` for $\rho$.

The definition uses `weylAction` at $g^{-1}$ so that the action on the split
part is $\operatorname{Ad}(g)$. Under `IsConnectedRealPoints` and the
condition $\chi(m_i)=-1$ for all indices, `card_reflectionActions` identifies
the cardinality of this set with that of `parityDual`.

The proof constructs the bijection. A single reflection preserves the split
part in both directions by the coroot formula and involutivity. Multiplying
these representatives realizes every subset of the indices, since each
reflection fixes all other coroots. Equal supports give equal Cartan actions
by `CayleyReflectionCharacter`, and equal split actions give equal supports
by evaluation on the split coroots. Send a split action to the sum of the
coordinate forms in its support. The character calculation in
`CayleyReflectionCharacter` and the parity tests place this form in
`parityDual`. Conversely, every binary form is a sum of coordinate forms,
as is seen by expanding vectors in the coordinate basis. For a form in
`parityDual`, each coordinate in that sum passes the parity test and the
corresponding reflection product preserves the character.

For the decomposition criterion assume `R.IsConnectedRealPoints` and
`S.zeroLevi.IsIrreducibleDiscreteSeries ρ` for the entire coefficient.
Fix a series Cartan for $\rho$ and a purely imaginary exponent $\nu$.
Assume that the split test set contains `S.imaginaryTraceDual ν` and that
`IsOddOn` holds on the combined test vectors. Then `CayleyOddCharacter`
permits the family of `CayleyVanishingFamily`,
and $\chi$ is odd on all its coroot signs. The final theorem applies the
count and `CayleyParityDual` to obtain `HasCayleyDecomposition` under the
additional hypothesis that the complex dimension of the induced commutant
is bounded by the number of these split actions. It does not prove this
analytic estimate.
