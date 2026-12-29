# The Galois action on the algebraic fundamental group

Let $k\subset E\subset\Omega$ be a tower of fields with $\Omega$ a
separable closure of $k$ and $E/k$ Galois. Suppose $G$ is connected
reductive over $k$ and $i:T\to G$ is a maximal torus split by $E$.
`FundamentalSplittingActionStatement` asserts that there is a unique
representation
$$
\rho:\operatorname{Gal}(E/k)\longrightarrow
\operatorname{End}_{\mathbb Z}(\pi_1(G))
$$
whose pullback under restriction from $\operatorname{Gal}(\Omega/k)$
equals `fundamentalGroupGalois`. The module here is the algebraic
fundamental group computed over $\Omega$. Its chosen presentation may
use a different maximal torus from $T$.

This is a derived step for Arthur, *A stable trace formula III*, §7,
proof of Lemma 7.2, pp. 99–100. The kernel calculation on p. 100 uses
common Galois coordinates for the dual centre. Its character module is
the algebraic fundamental group of the group under consideration, which
in that calculation is the adjoint group of the quasisplit form.
Present the module by the cocharacters of $T$ modulo the image from
the simply connected cover. Splitting over $E$ gives descent of the
cocharacter action. The canonical equivariant comparison of
presentations then gives descent on the chosen module. This argument
works for arbitrary Galois $E/k$, including finite splitting fields.
