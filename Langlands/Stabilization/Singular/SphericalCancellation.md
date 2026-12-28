# Cancellation of signed spherical orbital integrals

This is the cancellation step of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.5, pp. 388–389, after a detecting adjoint lift has been found.

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ a connected reductive group over $F$. Give $G(F)$ its rational point topology. Take an integral model $M$ over the valuation ring with connected reductive special fiber and a closed split torus $S$ in the model which is maximal split in both fibers. Put $K=M(\mathcal O_F)$. Let $x\in G(F)$ have connected reductive full centralizer $I$. Supply a choice for the algebraic fundamental group of $I$ whose maximal torus satisfies `IsEllipticChoice` over $\bar F$.

`SphericalCancellationStatement` asserts that the index set $C$ of rational classes of the geometric conjugation orbit is finite and has representatives. `RepresentsLocalClasses` requires that the representative $y_c$ be conjugate over $F$ to each rational endpoint $gxg^{-1}$ indexed by $c$. For the usual Krull action of $\Gamma=\mathrm{Gal}(\bar F/F)$ it supplies local constancy of orbit maps, central fixation of the base point and the equivariant geometric stabilizer identification inverse to inclusion. For each fixed dual element $\kappa$ of the Galois module of the fundamental group of $I$, it supplies a weight $W$ on $C$. On the class of $g$ this is `singularPairing` applied to the class of $g^{-1}\sigma(g)$ in $I(\bar F)$.

Suppose $t\in G(\bar F)$ has central Galois discrepancies and $W$ on the class of $txt^{-1}$ differs from one. Take an $F$-automorphism inducing conjugation by $t$ on geometric points whose action $\alpha$ on $G(F)$ preserves $K$ in both directions and fixes the rational points of the generic split torus pointwise. For every bi-$K$-invariant complex function $f$ and every such family of representatives, `VanishesWithTransport` gives

$$
\sum_{c\in C} W(c)e(G_{y_c})\int_{G_{y_c}(F)\backslash G(F)}
    f(g^{-1}y_c g)\,d\nu_c(g)=0.
$$

Here `ConjugacyMeasures` uses a common regular two-sided Haar measure on $G(F)$, regular two-sided Haar measures $di_c$ on the rational point centralizers, and compatible left quotient measures, all on Borel spaces. If $y_d=r\alpha(y_c)r^{-1}$ for $r\in G(F)$, the continuous centralizer isomorphism $b\mapsto r\alpha(b)r^{-1}$ must carry $di_c$ to $di_d$. The integral is the Lean Bochner integral. The assertion is a vanishing identity and makes no separate integrability claim. It leaves construction of the lift and the model torus to the application.
