# Integrability under a proper orbit projection

`Langlands.Endoscopy.SimultaneousTransfer.orbitIntegrable` proves
[`OrbitIntegrableStatement`](OrbitRestriction.md). Let $Q=H\backslash A$
carry the quotient topology, its Borel structure and the compatible
measure $\nu$ from [`OrbitMeasure`](Centralizer.md). The projection
$r\colon A\to Q$ is a quotient map by `leftQuotient_isOpenQuotientMap`.
Hence continuity of $f\circ r$ implies continuity of $f\colon Q\to\mathbb C$.

Let $\pi\colon Q\to X$ be the given proper map. By hypothesis there is a
compact $K\subseteq X$ with $\{q:f(q)\ne 0\}\subseteq\pi^{-1}(K)$.
Since $X$ is Hausdorff, $K$ is closed. Continuity of $\pi$ makes its
preimage closed as well, so the inclusion extends to the closure

$$
\operatorname{tsupport}(f)=\overline{\{q:f(q)\ne 0\}}\subseteq\pi^{-1}(K).
$$

Properness makes $\pi^{-1}(K)$ compact. Its closed subset
$\operatorname{tsupport}(f)$ is therefore compact. Compatibility gives
regularity of $\nu$ through `m.compat.regular`, in particular finiteness
on compact sets. Mathlib's `Continuous.integrable_of_hasCompactSupport`
now gives Bochner integrability of $f$ with respect to $\nu$.

The distinction between $f$ and $\pi$ allows support to be measured after
projection. For instance, Mœglin–Waldspurger use auxiliary tests with
compact support modulo $C_1(F)$ in *Stabilisation de la formule des traces
tordue*, vol. 1, I.2.4, p. 34 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
Here $f$ can evaluate the test on the lifted orbit while $\pi$ records
the projected orbit. Properness of that projection remains a hypothesis.
