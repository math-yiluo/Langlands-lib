# Character derivatives in tame coordinates

Let $p$ be a geometric point and $\chi$ a rational character after base
change to the separable closure. The function used to test the derivative
is $\chi(\operatorname{move}(p))$. Conjugation cancels in a character,
so this value equals $\chi(a^{-1}p)$.

`sections_conjugate` compares the point action with rational conjugation
under the section equivalence. This gives `eval_smul` by transport of
characters. On the subgroup constructed in `exists_level`, the inverse
transported character equals the initial character. Indeed, restriction
to the pinned maximal split torus is injective. Its values there can be
read on chart points since the chart conjugator cancels. The action on
weights is trivial on this subgroup, so the torus action in `Realizes`
and the transport formula give equality of these values. Character
separation on the split torus concludes the comparison. The subgroup
also fixes $a$, giving equivariance of the test function.

For arbitrary $\sigma$, `eval_twist_eq` identifies the translated function
after applying $\sigma^{-1}$ on the output with a constant times the
inverse transported character. Thus `jet_smul` and `jet_character` give
the required regular representatives, while `move_integral` and the
model criterion give integrality. `test_jet` now implies that the
character tangent scalar times the value at the base section reduces to
zero. The character value at the inverse section is integral, so
multiplication by it shows that the tangent scalar itself reduces to zero.
