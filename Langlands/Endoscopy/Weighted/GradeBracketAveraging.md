# Averaging a bracket solution over a diagonalizable group

Waldspurger, *Endoscopie et changement de caractéristique*, Lemmes 2.9.1
and 2.9.2 (pp. 26–27), uses projection to a grade and surjectivity of a
bracket map. This module proves a projection lemma for the bracket equation
over the base ring. It works even when the rational points of the acting
group do not distinguish the grades.

Let a diagonalizable group with character group $\Lambda$ act by
automorphisms on an affine group scheme $G$ locally of finite type over
a commutative ring $R$. Suppose $x,y\in\operatorname{Lie}(G)(R)$ transform
by the same character and $[z,x]=y$. Then `invariantPart_lie` and
`invariantPart_mem_range` in `Langlands.GroupScheme.Diagonalizable.Averaging`
give a solution in the image of the differential of the inclusion of the
fixed subgroup, provided the latter is represented by an affine group scheme.

## Proof

1. `AutomorphicAction.differential_lie` proves bracket compatibility over
   every $R$-algebra $A$ for any group scheme acting by automorphisms on
   affine $G$. In the iterated dual numbers on $A$, evaluate the two tangent
   vectors along independent square-zero elements $\varepsilon,\delta$.
   The commutator formula `commutator_dualLift` evaluates the bracket along
   $\varepsilon\delta$. The group automorphism preserves this commutator,
   and the inclusion of the dual numbers along $\varepsilon\delta$ is
   injective. Affineness allows the equality to be read back on points.
2. `orbitVector` applies the universal point $t$ over $R[\Lambda]$ to
   the scalar extension of $z$. Define `invariantPart` to be its coefficient
   at $0\in\Lambda$. After any scalar extension, translation by a point of the
   acting group acts on this orbit vector by the differential and leaves the
   zero coefficient unchanged. This proves `differential_invariantPart`.
   The description of the Lie algebra of the fixed subgroup by invariants
   gives `invariantPart_mem_range`. The zero coefficient of a constant
   vector is the original vector. Thus an invariant vector is unchanged
   by projection. This yields `invariantPart_eq_self_iff` for a represented
   fixed subgroup and `invariantPart_idempotent` even without choosing a
   representing group.
3. Apply $t$ to the bracket equation. Cancel the common character value
   of $x$ and $y$, a unit, to get $[t z,x]=y$ over $R[\Lambda]$.
   The proof reconstructs the orbit vector from a finite sum of monomials
   and uses bilinearity to commute taking the zero coefficient with
   bracketing against the constant vector $x$. This gives
   $[\operatorname{invariantPart}(z),x]=y$.
