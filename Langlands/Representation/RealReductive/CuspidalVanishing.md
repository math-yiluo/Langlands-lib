# Vanishing of cusp forms in the absence of compact Cartans

`cuspidalVanishing` proves the first assertion of Wallach, *Real Reductive
Groups I* (1988), §7.6.1, pp. 254–255. If $G$ is of inner type,
$G={}^0G$, and the Lie algebra has no compact Cartan subalgebra, then
every full group cusp form on $G$ is identically zero.

The proof applies `splitOrbitalEvaluation` to the identity component
$G^\circ$ and uses `cuspidalVanishingReduction` to pass to $G$. For each
$a\in G$, the restriction of $x\mapsto f(ax)$ to $G^\circ$ is Schwartz
and has vanishing split orbital integrals. A compact Cartan subalgebra
on the component would give one on $G$, so the evaluation theorem gives
$f(a)=0$. This implements the translation argument of §7.6.6, p. 257,
using left translations and allowing $a$ in every component.
