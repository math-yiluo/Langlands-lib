# Proof of the rational coset description

`rationalTwistedCosets` proves `RationalTwistedCosetsStatement`, the group
formulation of the changes of representatives in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, proof of Proposition 8.2.5, p. 145. The proof
uses only the five conditions of `IsFrobeniusModel` and
`TwistedCoset.descent` from `Langlands.Group.TwistedCosetProof`.

If \(p\delta(m)=m\), the equivariances identify \(D(m)\) with its image
under the twist by \(j\). Apply `TwistedCoset.descent`, which uses the Lang
condition on \(U\), to choose a representative \(g\) with \(j\rho(g)=g\).

For any two solutions \(g,g'\), their ratio \(g^{-1}g'\) is fixed by
\(\rho\) (the private lemma `fixed_ratio`). So it has a preimage in \(H\),
and this preimage is unique because \(i\) is injective. If \(g\) and
\(g'\) represent the same coset, the ratio lies in \(U\), and integral
reflection, \(i^{-1}(U)=K\), puts its preimage in \(K\). This proves
the uniqueness assertion. Applying the ratio calculation to \(b,g\)
now gives a representative of the form \(b i(h)\) for every fixed point.

Integral reflection also shows that \([b i(h)]=[b i(h')]\) holds exactly
when \([h]=[h']\) in \(H/K\). Thus sending each point to the coset of its
chosen \(h\) gives an injection and the formula for all representatives.
Conversely, if \(R(b i(h))\), take a point over that coset. Since
\(\rho(i(h))=i(h)\), we have \(j\rho(b i(h))=b i(h)\). Equivariance and
injectivity of \(D\) then make the point twisted fixed. This proves
surjectivity. The exact image criterion and the same equality of cosets
give independence of the test from the representative.

Finally, apply \(D\) to the arrow equation and use
\(t b i(h)=b i(dh)\). The representative formula translates this equality
back into the asserted equality of rational cosets.
