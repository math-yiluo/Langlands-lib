# The central boundary for the sign

Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983),
pp. 291–292, applies the restriction of the half-sum of positive roots to
the boundary of an adjoint cocycle. In characteristic zero the calculation
can be made using continuous Galois cochains. In that application $H$ is
the group of geometric points of the simply connected cover of the adjoint
group of the quasi-split form. The character takes values in the two signs.

Let the topological group $\Gamma$ act on $H$ by automorphisms. Assume
that for every $h\in H$ the map $\sigma\mapsto\sigma(h)$ is locally constant.
This is continuity of the action with $H$ discrete. Independently,
`AdjointLift` retains the locally constant cochain $u$ in the cover. The
condition on its defect $u_σ\,σ(u_τ)u_{στ}^{-1}$ says exactly that the
image modulo the centre is a cocycle. `SignDefectStatement` treats any
invariant central sign character. It gives a locally constant two-cocycle,
identically one for the trivial character. The character of an empty root
system is an example of that case.

The second assertion compares two lifts. Let $\Delta$ be a group with a
topology and an action $b$ on $L$ by automorphisms. Pull back along a
continuous homomorphism $\varphi:\Delta\to\Gamma$ and apply an equivariant
homomorphism $\psi:H\to L$. The two invariant characters $\chi,\chi'$
must agree on corresponding central elements. Suppose that $d\in L$ and
a locally constant cochain $t:\Delta\to Z(L)$ give the second lift by

$$u'(\sigma)=t(\sigma)d^{-1}\psi(u(\varphi(\sigma)))b(\sigma)(d).$$

Then $\chi'\circ t$ is locally constant. Pointwise, the sign of the new
defect is the pulled back sign of the original defect multiplied by the
coboundary of $\chi'\circ t$. This comparison does not require continuity
of multiplication on $\Delta$ or assert local constancy of the new defect.
The statement is about cochains and does not assert the existence of a
cover, a lift or an identification of local forms.
