# Detecting an Iwahori–Weyl motion on positions

The action defined in [FacetIwahoriHecke](FacetIwahoriHecke.md) uses permutations of the whole rational toral space. `Transport.iwahoriWeyl_fixed_outside` shows by subgroup closure that every permutation in the group fixes the complement of the positions pointwise. Its injectivity then gives `Transport.position_iwahoriWeyl`. Restriction of a permutation and its inverse to the positions defines a group homomorphism `Transport.positionAction`. It is injective because the values on the complement are prescribed (`Transport.positionAction_injective`).

The position equations are affine, so any rational combination $v+s(z-v)$ of two positions is a position (`Transport.Position.affine`). The generators respect these combinations by linearity of `toralMotion`. The property passes to products and inverses by preservation of positions, giving `Transport.iwahoriWeyl_affine`. These facts use only the transport.

## Invariance of displacements

Assume `C.Realizes t` and let $v_0$ be a position. The difference $v-v_0$ for another position need only be invariant on the roots. In `Chart.Realizes.exists_direction_sub` we average this difference over the finite group of character actions (`weightImageStatement`), as in [FacetRootSlopes](FacetRootSlopes.md). Right multiplication permutes the summands, so the average $c$ is invariant on every character. Every summand before division agrees with $v-v_0$ on the roots, by subtraction of the position equations.

Each generating reflection of `leviWeyl D R` changes a character by a multiple of a root of $R$. Hence its dual fixes every direction vanishing on those roots, and the same holds for the whole group (`toralMotion_central`). In particular $v-v_0-c$ is fixed. For $w$ in `t.linearWeyl` the displacement of `weylMotion v₀ w` at $v$ is therefore $w c-c$, invariant on every character (`Chart.Realizes.weyl_displacement`). This also implies preservation of the positions by `weylMotion` itself. The translations in `t.translations` are invariant by definition. For products the displacements add at successive positions, and for inverses they negate at the inverse image. Thus `Chart.Realizes.iwahoriWeyl_displacement` holds for the entire group.

## Detection by bounds and heights

`Chart.Carries.target_eq` compares two targets $z,z'$ of the same rational element from the same source when $z-z'$ is invariant. Composing the inverse move with the second gives a move by the identity from $z$ to $z'$. Its bounds agree at all depths, so `Chart.splitBound_eq_iff` gives equality on every root. Zero height of the identity gives equality on every restricted rational character. The invariant direction $z-z'$ is then zero by `SubsystemMotion.eq_zero_of_invariant` from [FacetSubsystemMotion](FacetSubsystemMotion.md).

If the element fixes a position, its lifted motion fixes this position by the displacement result and the same test (`Chart.Lifts.apply_eq_of_fixes`). For any two lifted motions the difference of their targets is a difference of two invariant displacements. The motions agree on positions by detection. Injectivity of the restricted action gives `Chart.Lifts.unique` without any hypothesis that the rational element belongs to the normalizer.
