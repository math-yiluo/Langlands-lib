# Character orders under scalar extension

The ramification power law for two integer-valued valuations gives
`IntegerValuation.hasExtension_of_pow`, which identifies the valuation ring
downstairs with the restriction of the upper valuation ring. The power is
positive by evaluating the law at zero. On units the same law multiplies
the real order by the ramification index $e$.

`MaximalUnramified.valuation_invariant_of_pow` uses the Henselian property
and algebraically closed residue field of the finite extension of the
maximal unramified field. Pulling back the valuation along an automorphism
gives an equivalent valuation by `isEquiv_comap_ringEquiv`. Surjectivity
then gives equality of the normalized integer valuations.

For a finite Galois extension $\ell/k$, the order of the field norm follows
by taking the order of the product of Galois conjugates. For an upper
rational character $\chi$ and a lower rational point $g$, the identity
`normCharacter_eval` gives the corresponding character formula

$$
e\,\operatorname{ord}_k\big((N\chi)(g)\big)
= [\ell:k]\,\operatorname{ord}_{\ell}\big(\chi(g_{\ell})\big).
$$

These are valuation and norm consequences of the ramification convention
in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §7.9,
and of the use of rational character valuations for the enlarged
building in §4.3.5. The formula is used to transfer the central component
of a normalizer action in the setting of Lemma 14.8.3.
