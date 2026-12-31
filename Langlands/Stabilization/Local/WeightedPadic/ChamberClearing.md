# Removing common rank-one factors

`ClearingReductionStatement` is the implication from `ChamberClearingStatement` to `UnitaryWeightStatement`. It is an internal criterion for the regularity assertion in Waldspurger, *La formule des traces locale tordue*, §2.7, p. 39. The form of the criterion comes from the full and half shifts in Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2, Lemma 2.1 and Proposition 2.3. It uses the rank-one corrections of `RootCorrection` and includes the Laurent presentation needed for the nonarchimedean weight.

## The clearing hypothesis

Take the rational chambers and standard pairs of `BlockAssembly`, with a full lattice and a tempered inducing representation over a nonarchimedean local field of characteristic zero. Write $S$ for the common regular set. `PoleFreeOn S` means that a function on the torus agrees on $S$ with a Laurent fraction having scalar denominator nowhere zero on the entire unitary torus. This definition works for both scalar and operator numerators.

`ChamberClearingStatement` asks for finitely many endomorphisms $T_i$ of the base fixed space summing to the identity, each satisfying `RationalChambers.ClearedPart`. This permits decomposition by inducing summands with different return scalars. No orthogonality or idempotence of the $T_i$ is assumed.

Fix one $T=T_i$. In chamber $P$ let $J_P(s)$ and $J'_P(s)$ denote the standard operators in the two directions at auxiliary variable zero. Put $B_P(s)=J'_P(s)J_P(s)$ and $W_P(s,t)=J'_P(s)J_P(t)T$. The data for the part are scalar factors $r_P$, nonzero on $S$, and pole-free fractions $U_P,V_P,m_P$ in the forward, reverse and scalar spaces respectively. The required identities for $s,t,z\in S$ are

$$
 W_P(s,t)=r_P(s)r_P(t)V_P(s)U_P(t),\qquad
 m_P(z) B_P(z) W_P(s,t)=r_P(z)^2 W_P(s,t).
$$

In particular the return identity only tests the image of these mixed products. The same $r_P$ clears both directions in the product. At each $s\in S$ its relative shift must factor near $l=0$ as

$$
 \frac{r_P(s+\mathrm{shift}(l))}{r_P(s)}
   =\prod_{\alpha\in R\cap P} f_\alpha(l(\alpha|_a)).
$$

The $f_\alpha$ may depend on $s$ and the part but are common to all chambers. They are differentiable at zero with value one.

## The claimed deduction

Assume the clearing hypothesis and take standard pairs also satisfying `RegularData` on $S$. At every unitary parameter there should be a Laurent denominator nonzero there, with an operator Laurent numerator representing the half-shift weight on $S$ after clearing that denominator. The reason for the common factor in both directions is that the chamber on each part then carries a factor $r_P(s)r_P(s+\mathrm{shift}(l))/r_P(s+\mathrm{shift}(l/2))^2$. Its reciprocal is a root product with constant first jet. Removing it preserves the weighted limit. The hypothesis of this implication contains the representation-theoretic clearing problem.
