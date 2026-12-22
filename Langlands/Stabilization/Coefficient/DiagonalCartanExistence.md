# Maximal tori of connected reductive matrix groups

`DiagonalCartanExistenceStatement` asserts that a subgroup $H\subset\mathrm{GL}_n(\mathbb C)$ with the following three properties satisfies [`HasDiagonalCartan`](Outer.md):

* $H$ is Zariski closed (`StandardModel.Algebraic`): every invertible matrix at which all polynomials in the matrix entries that vanish on $H$ also vanish lies in $H$.
* $H$ is connected in the classical topology of $\mathrm{GL}_n(\mathbb C)$.
* Every normal subgroup of $H$ consisting of unipotent matrices (elements $g$ with $g-1$ nilpotent) is trivial.

`HasDiagonalCartan H` asks for a subgroup $T\subset H$ that is simultaneously diagonalizable by one matrix $b$, such that two conditions hold:

* every matrix normalizing $H$ becomes a normalizer of $T$ after left multiplication by some element of $H$;
* every matrix normalizing $H$ and centralizing $T$ acts on $H$ by conjugation by an element of $H$.

This is the condition used by `OuterFiniteStatement` in the module `Langlands.Stabilization.Coefficient.Outer`.

## Mathematical origin

The statement is derived from the structure theory of connected reductive groups over $\mathbb C$, and the intended witness $T$ is a maximal torus of $H$.

* Connectedness in the classical topology and connectedness in the Zariski topology agree for a Zariski-closed subgroup of $\mathrm{GL}_n(\mathbb C)$: Borel, *Lie Groups and Linear Algebraic Groups, I. Complex and Real Groups*, §3.5 (PDF p. 13). So $H$ is a connected linear algebraic group.
* The unipotent radical of $H$ is a normal subgroup consisting of unipotent elements, so the third hypothesis makes $H$ reductive.
* A torus in $\mathrm{GL}_n(\mathbb C)$ is simultaneously diagonalizable.
* A matrix $x$ normalizing $H$ induces an algebraic automorphism of $H$, so $xTx^{-1}$ is again a maximal torus of $H$. Maximal tori of a connected linear algebraic group over an algebraically closed field are conjugate (Conrad, *Reductive group schemes* (2014), Theorem 1.1.19, p. 14). This gives the first condition.
* If $x$ also centralizes $T$, conjugation by $x$ is an automorphism of $(H,T)$ that acts trivially on the root datum. By Conrad, Corollary 1.5.3, p. 41, the kernel of $\mathrm{Aut}(H,T)\to\mathrm{Aut}(R(H,T))$ consists of the conjugations by elements of $T$. This gives the second condition.

The module states the theorem and does not prove it.
