# Duality for inertia coinvariants

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.9, Proposition 3.9.2 on p. 50, the deduction after Lemma 3.9.4
on p. 51 and the dual image on p. 53. The registered PDF is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The step after 3.9.4 dualizes an integral coinvariant quotient. This module
isolates that step for any group $I$ acting on an additive abelian group $M$
by a representation $\rho$ over $\mathbb Z$. Write $q:M\to M_I$ for the
quotient by the integral span of $\rho(\sigma)m-m$. In particular this
quotient retains torsion. With the chosen geometric point in 3.9.2 the
application takes $M=X_*(T)$ with inertia acting through $\pi_a^\bullet$.
Invariants under this action are invariants under its image, since each
image element has a preimage in inertia.

For every commutative test ring $R$, `fixedDualPoints ρ R` consists of
homomorphisms $\kappa:M\to R^\times$ with
$\kappa(\rho(\sigma)m)=\kappa(m)$ for all $\sigma,m$.
`coinvariantDualEquiv ρ R` sends a character of $M_I$ to its composite
with $q$. Its inverse uses `Representation.Coinvariants.lift` after writing
the units additively. Surjectivity of $q$ lets one check the inverse on
representatives. The definition works with ring coefficients so it includes
points over nonreduced algebras and over the coefficient field of p. 50.

`CoinvariantDualStatement` states the scheme version over any commutative
base ring $A$. For $D_A(M)=\operatorname{Spec}(A[M])$ the morphism
$D_A(q):D_A(M_I)\to D_A(M)$ is a closed immersion. A point on *every*
test scheme $U$ over $A$ factors uniquely through it exactly when fixed by
each $D_A(\rho(\sigma))$. These are the same equations as for the
contragredient action, since inversion permutes $I$. The statement includes
the natural square for an intertwiner $M\to N$. It also gives the square
for each ambient group element acting on the coinvariants by a normal
subgroup, as needed when inertia is normal in an arithmetic group.
The squares follow formally from functoriality of the quotient and
contravariance of $D_A$. This is a derived statement about the duality step.
The geometric comparison with the connected Néron quotient and the
identification of the arithmetic action in that comparison are separate.

The last line of 3.9.2 on p. 50 prints $\pi_0(P_{\bar v}(J_a^0))$ as the
group to be contained in the Weyl group. The argument on p. 53 uses
$\pi_a^\bullet(I_v)\subset W(\widehat H)$, where $\widehat H$ is the
identity component of the centralizer of $\kappa$. The inertia image acts
in the Weyl group. The first component group is instead identified with
an integral coinvariant group, which can even be infinite for a split
torus. The fixed subgroup above is the ambient group for the second
assertion of 3.9.2. The Weyl containment condition on its elements is an
additional step beyond this module.
