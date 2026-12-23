# The support of a regular discrete occurrence

Fix a compact Cartan and positive system $Q$ under `IsConnectedRealPoints`. Use Haar measure on the norm-one subgroup. For a fixed representation $\pi$ and split character $\xi$, suppose a genuine character $\eta$ occurs with nonzero coefficient and its real Cartan Weyl orbit map is injective. Then `occurrence_iff_translate` proves that a character $\sigma$ occurs exactly when there is a unique real Weyl element $w$ with

$$\eta\circ\operatorname{rhoCoverWeylMap}(w)=\sigma.$$

`occurrenceEquiv` packages this bijection. In particular `card_occurrences` counts the occurrences by the order of the real Weyl group when $\eta$ has regular differential. `Frame.occurrence_iff_weight_translate` applies the result to a signed weight of a discrete sum on a frame with independent forms.

The argument derives a formula with nonzero scalar from the given occurrence by `exists_strongFormula` and `StrongFormula.scalar_ne` in `ProductRealExpansion`. In `SeriesFormula.translate`, regular character uniqueness identifies the function witnessing any other occurrence with the one in the formula on the regular locus. The coefficient calculation puts the character in the orbit of the formula's genuine character $\tau$. Conversely `SeriesFormula.occurs` gives every translate when the orbit map at $\tau$ is injective.

Suppose $v$ transports $\tau$ to $\eta$. The composition identity `translate_mul` shows that injectivity at $\eta$ implies injectivity at $\tau$. If $u$ transports $\tau$ to $\sigma$, then $uv^{-1}$ transports $\eta$ to $\sigma$. In the reverse direction, a translate by $w$ of $\eta$ is a translate by $wv$ of $\tau$. These arguments concern all genuine characters in the numerator of a single representation. They impose no identification of the real Weyl group with the signed permutations of a chamber.
