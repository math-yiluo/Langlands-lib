# Finiteness of local first Galois cohomology for tori

`LocalTorusH1FinitenessStatement.{u}` concerns any nonarchimedean local field
$F$ of characteristic zero and any algebraic closure $K/F$ in the same
universe. It asks for `HasFiniteGaloisH1 F K T` for each group scheme $T$
over $F$ satisfying `IsTorus T`. This includes rank zero and every nonsplit
torus. No splitting field or embedding in an ambient group is assumed.

`IsFiniteGaloisCocycle` uses the `rationalPoints` of the actual base change
and the action `rationalConjugate`. It imposes
$c(στ)=c(σ)σ(c(τ))$ and triviality on the fixing subgroup of some finite
intermediate extension, as in `GaloisCocycleFiniteRecovery`. For the Krull
topology and discrete coefficients this is the continuity condition.
Indeed the cocycle law gives $c(1)=1$, so continuity gives such a subgroup
by the neighbourhood basis at the identity. Conversely the law makes $c$
constant on every left coset of that open subgroup.

`HasFiniteGaloisH1` supplies a family $r_i$ of such cocycles indexed by
`Fin n`. For each $c$ it gives an index and a single $t∈T(K)$ with
$c(σ)=t^{-1}r_i(σ)σ(t)$ for every $σ$. Repetitions are allowed. For a
transporter $g$ with difference $g^{-1}σ(g)$, replacing $g$ by $gt$
changes the difference by exactly this formula.

This is an internal cohomological input to the rational conjugacy problem
in David Renard, *Représentations des groupes réductifs p-adiques*, 9 July
2026, § V.2.1, printed p. 104 (PDF p. 110), paragraph on maximal tori
(`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).
Renard states finiteness of rational conjugacy classes in characteristic
zero there. The present assertion isolates the cohomology needed when
transporter differences take values in a fixed realized torus. The passage
does not state this auxiliary assertion. This module gives its formulation.
