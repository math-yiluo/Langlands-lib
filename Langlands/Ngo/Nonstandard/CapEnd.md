# Endomorphisms preserving a derived cap action

For the cap construction of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.5–7.4.6, a summand must inherit the action. Here the projector comes from the character average of `Langlands.Ngo.Support.CharacterAverage`. The following algebraic argument also works when the chosen lifts of the group action satisfy the group law only after taking cohomology.

Let $c:H\otimes A\to A$ be any morphism in a monoidal preadditive category. Define `capEnd c` as the subring of $\operatorname{End}(A)$ consisting of those $f$ for which
$$
c\circ(1_H\otimes f)=f\circ c.
$$
Additivity of tensoring by $H$ and functoriality of the tensor product give the subring axioms. `rightScalar_mem_capEnd` conjugates $1_A\otimes a$ by the right unitor for any endomorphism $a$ of the unit. Naturality of the associator and right unitor and the interchange law show that this scalar belongs to `capEnd c`.

For bounded constructible complexes over the geometric base, `corrected_capEnd` assumes that every lift $\phi_g$ preserves $c$. The coefficient of each $\phi_g$ in the character average $e$ acts by just such a right scalar. Hence $e$ belongs to the subring, as does
$$
1-\bigl(1-e^{m+1}\bigr)^{m+1}.
$$
Consequently any retract whose projector equals this expression has a projector preserving $c$. The argument applies to every character and every natural $m$. It assumes the projector identity and makes no claim that the expression is idempotent for an arbitrary $m$.
