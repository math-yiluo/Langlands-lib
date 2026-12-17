# Split phases acting on the compact normalizer

Let $P$ be minimal in an inner type group and let $H$ be an integral direction. The automorphism `IntegralDirection.normalizerTwist` of the compact Weyl normalizer is conjugation by $u=\exp(\pi iH)$ in the complexified ambient algebra. It is involutive, fixes the zero Levi pointwise, and sends a compact reflection lift $r$ for $\alpha$ to $(r^2)^n r$ for $n=\alpha(H)$. In particular the lift is fixed for even $n$ and inverted for odd $n$.

The faithful realization `normalizerUnit` satisfies $k\exp(\pi iX)=\exp(\pi i\operatorname{Ad}(k)X)k$ by the corresponding identity before exponentiation. This gives commutation with the zero Levi. For a reflection, $H-\operatorname{Ad}(r)H=nH_\alpha$. The phase of the coroot equals $r^2$ by `sign_phase`, yielding the formula. The square of the coroot sign is one, giving the parity rule.

To prove that conjugation restricts to a real automorphism, take the subgroup of elements $k$ admitting a partner $j$ in the compact normalizer with $uk=ju$ and $uj=ku$. The zero Levi and the chosen reflection lifts belong to this subgroup by the formulas above. `exists_reflection_correction` shows it contains the whole normalizer. Cancellation and faithfulness give uniqueness of partners and thus the involutive multiplicative equivalence.

This is an internal construction for comparing compact labels using the coroot sign and normalizer generation lemmas.
