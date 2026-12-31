# Counting constituents over one unramified orbit

Fix a source space $X$ with ambient group $G$, twist $\theta$ and character $\omega$. Use `RepresentedParabolic.ParabolicDatum` for a rational parabolic $P$ with Levi $M$ and specified radical and multiplication isomorphism. Write $m$ for the embedding of $M$ in $G$. In the `Generation.Support` namespace, `pair` retains just the parabolic and Levi data together with ambient reductivity. `induction` is `leviInductionFunctor`, normalized induction on the actual point groups. The scoped instances give the Levi's affine and finite type structures from connected reductivity and use the nonarchimedean group structure on rational points. `Occurs` asks for an injection of the ordinary representation of a tempered pair into the induction. `Discrete` requires irreducibility and square integrability modulo the full center for every Haar measure on that quotient. `Parameters` uses the unitary unramified characters defined by rational norms.

## Symmetries

For a representation $\delta$ of $M(F)$, `symmetries X P δ` consists of scheme automorphisms $\beta$ of $M$ of either of two kinds. In both equations $T$ is a complex linear automorphism of the carrier.

* An ordinary symmetry is induced via $m$ by some $\operatorname{Int}(g)$ with $g\in G(F)$ and satisfies $\delta(\beta x)T=T\delta(x)$.
* A twisted symmetry is induced via $m$ by some $\operatorname{Int}(g)\theta$ and satisfies $\delta(\beta x)T=\omega(m(x))T\delta(x)$.

`Rigid X P δ` requires a member of this set whose geometric action on the embedded Levi is induced by $\operatorname{Int}(g)\theta$ for a rational $g$. It also requires that every central cocharacter of $M$ fixed by the whole set have central composite with $m$. The first requirement concerns the action of a member on the Levi, so exhibiting a twisted symmetry suffices even when the two types of geometric action overlap.

## Finiteness within an orbit

`finite_orbit` takes one discrete series $\sigma$ of $M(F)$ and a family of irreducible $\delta_i$ equivalent to twists of $\sigma$ by unitary unramified $\xi_i$. Assume each $\delta_i$ is rigid in the stated sense and each irreducible tempered pair $\tau_i$ occurs for $\delta_i$. In any full lattice coordinates for the ambient twisted height image, the range of `twistClass` on the family is finite.

Choose the unitary central character $c$ of $\sigma$ supplied by square integrability. On a central point $x$, $\delta_i(x)$ acts by $c(x)\xi_i(x)$. The defining equations of the symmetries, applied to a nonzero vector, give the two alternatives of `finite_kernel_restrictions` with multiplier $\omega\circ m$. Constancy of $\xi_i$ on valuation fibers follows from triviality on the common norm kernel. Hence only finitely many restrictions to the kernel of the ambient height on $M(F)$ occur.

For a fixed index $i$ take all $j$ with the same restriction. By `exists_ambientCharacter` there is an imaginary character $\chi$ with $(\chi\circ m)\xi_j=\xi_i$. It is continuous by local constancy of the height coordinates and unramified by the formula for the logarithm in terms of valuation. The equivalences with twists of $\sigma$ now identify $(\chi\circ m)\delta_j$ with $\delta_i$. Twisting the injection for $\tau_j$ and using `leviInductionUnramifiedTwistIso` puts the corresponding imaginary twist of $\tau_j$ into the induction of $\delta_i$. This induction has finite length by `leviInductionFiniteLength`. Thus `finite_twistClass` applies on the fiber. `finite_by_fibers` takes the finite union over the attained restrictions.
