# Alternating differences of Hecke traces

Fix a level $U$, a splitting at $p$ with local subgroup $L_p$, and a rational
spherical test $f$ for $L_p$. Let $Y_i$, for $0\le i<N$, be smooth representations
over a characteristic-zero field $k$, carrying an action of a group $\Gamma$
commuting with the adelic action. For a label $g$ let $D_U(g)$ be the raw
equal-level Hecke operator and $f_U$ the split local action. Then
`cellAlternatingTrace` is

$$\sum_{i<N}(-1)^i\left(n\operatorname{tr}(D_U(g)\circ\gamma)
  -\operatorname{tr}(D_U(g)\circ f_U)\right)$$

on the $U$-fixed spaces, where $\gamma\in\Gamma$. The expression in parentheses
is `cellTraceDifference`. The definitions use `LinearMap.trace`, which is zero
over a field in infinite dimension. Admissibility ensures finite dimension in
the scalar extension lemmas and in the intended application to the tower.

This difference packages the comparison of Hecke–Galois and local traces
motivated by Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, §5, (5.1)–(5.3), pp. 661–663, with tower action as
in Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties*, III.1–2, pp. 90–95. The natural number $n$ is a parameter here.
In the Harris comparison it is the rank, which under the signature and rank
hypotheses equals the archimedean denominator in Kottwitz, Lemma 3.2, p. 659.
The Hasse-kernel cardinal counts the copies in the full tower on both sides
(Harris–Taylor, p. 92). For $g\in U$ the raw
operator is the identity and no index multiplies either trace.

* `cellTraceDifference_scalar` uses the scalar extension theorem for each trace.
  For the local trace the finite adelic Hecke combination uses the single
  label $g$ with rational coefficient one. The rational spherical function
  $f$ at $p$ remains arbitrary. `doubleCoset_smul`
  identifies the Hecke algebra action with the raw operator on fixed vectors.
  `cellAlternatingTrace_scalar` transports the signed sum along the field map.
* `cellAlternatingTrace_of_span` applies a common linear relation of operators
  in every degree, expands the traces and interchanges the finite sums. Thus
  vanishing on the spanning family implies vanishing on the given label.
* `cellAlternatingTrace_combination` expands the trace with an arbitrary finite
  Hecke test using `trace_levelHeckeCombination`, then sums first over degrees.
