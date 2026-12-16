# Stable and κ-orbital integrals on a geometric orbit

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.5.1 and Definition 1.7.1, pp. 14 and 16, fixes a Kostant base point $x=\epsilon(a)$ in the regular semisimple fibre. This module defines the finite sums for a left action and states `Langlands.Endoscopy.StableOrbit.OrbitalIndependenceStatement`, a consequence of the change of variables in that definition.

Let $R=G^\Gamma$. For each class $c$ of rational points of $Gx$ modulo $R$, an `OrbitalFamily` chooses $g_c$ with $y_c=g_c x$ in the given class, a measurable space on $R_{y_c}\backslash R$, and a measure $\nu_c$ there. `classIntegral` is the integral of $[a]\mapsto f(a^{-1}y_c)$ against $\nu_c$. The test function on the ambient space is used only on rational points, so one can extend a rational test function by zero. The integral is Lean's total Bochner integral.

`stableOrbitalIntegral` adds these integrals over the finite set of rational classes. Suppose the actions are compatible and each $\sigma\mapsto\sigma(g)$ is locally constant. Then `invariant` gives the class of $\sigma\mapsto g_c^{-1}\sigma(g_c)$ in locally constant cohomology of the geometric stabilizer $G_x$. For any complex function $w$ on these classes, `kappaOrbitalIntegral` is

$$\sum_c w([g_c^{-1}\sigma(g_c)])\int_{R_{y_c}\backslash R} f(a^{-1}y_c)\,d\nu_c([a]).$$

The specialization in Definition 1.7.1 uses $w(z)=\langle z,\kappa\rangle$ under the identification of $G_x$ with the regular centralizer. The ambient Haar measure gives the hyperspecial subgroup volume one, and the measures in the denominators come from one Haar measure on the regular centralizer. The general sum takes the weight and quotient measures as inputs. It assumes finiteness and makes no assertion about local duality, convergence, or the construction of quotient measures.

`IsTransported` means that in each class some $r\in R$ moves $y$ to $y'$ and $[a]\mapsto[ra]$ is a measure-preserving measurable equivalence of the indicated left quotients. The statement asserts equality of both sums under this hypothesis and identifies the constant weight one with the stable sum. The reason for the direction of translation is $(ra)^{-1}y'=a^{-1}y$. Two transporters with endpoints related by $r$ differ by left multiplication by $r$ and right multiplication by an element of $G_x$, which changes the cocycle by a coboundary. The implication from transport of centralizer Haar measures to `IsTransported` is separate.
