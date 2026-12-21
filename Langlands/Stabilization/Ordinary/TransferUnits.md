# Comparing central units at the places added to a level

`TransferUnits` derives a comparison between the units in
`Langlands.Endoscopy.Global.PlaceTests` and the central function
`awayUnit` of `Langlands.TraceFormula.Ordinary.Global`. The latter takes a
circle-valued character on a subgroup. The former starts with a character
valued in $\mathbb C^\times$ on a group mapping into each component.

Let $e_i$ denote the central homomorphism into component $i$, $K_i$ its
compact level and $\chi$ the character. Unramifiedness means
$\chi(z)=1$ whenever $e_i(z)\in K_i$. If $e_i(z)=e_i(w)$, apply this
condition to $zw^{-1}$ to get $\chi(z)=\chi(w)$. Thus for unitary $\chi$
the function
$$
\omega_i(e_i(z))=\chi(z)
$$
defines a circle-valued character on the image. `imageCharacter` uses a
chosen preimage, and `imageCharacter_apply` computes the result at every
image point. `imageCharacter_unramified` shows triviality on the
intersection with $K_i$. The lemma `local_unitary` obtains the norm
condition for a local restriction of a unitary automorphic character.

Suppose $f$ satisfies `LocalTestData.IsUnitTest`.
`eval_eq_awayUnit` identifies its value on component $i$ at $x$ with
`awayUnit` for $(K_i,\operatorname{im} e_i,\omega_i)$. At $x=k e_i(z)$
with $k\in K_i$, both sides are $\chi(z)^{-1}$ by `unit_value` and
`awayUnit_mul`. If the first side is nonzero, some $e_i(z)x$ lies in
$K_i$. Centrality then puts $x$ in $K_i\operatorname{im}e_i$, proving
the vanishing assertion off this set.

For a finite product, `awayUnit_pi` first proves triviality of the
product character on the intersection. When every coordinate lies in
the required product set, assemble the coordinate decompositions and
apply `awayUnit_mul` on both sides. Otherwise a zero factor forces both
sides to vanish. Applying this formula to `PlaceTests.unit_spec` and the
component comparison gives `eval_units` for any finite family of good
finite places with unitary local characters. This compares the inserted
factors as functions on their finite product. Identification with an
adelic subgroup and restriction to a height domain are separate questions.
