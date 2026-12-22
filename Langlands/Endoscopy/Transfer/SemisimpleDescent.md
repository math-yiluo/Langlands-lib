# Semisimple descent and local transfer

`Langlands.Endoscopy.Transfer.Descent.SemisimpleDescentStatement` isolates the passage from relative factors to descent of a matching sum and the passage from local to global solutions over a nonarchimedean local field of characteristic zero. It is derived from Langlands–Shelstad, *Descent for transfer factors* (1990), §§1.5–1.7, pp. 5–6, §§2.1–2.3, pp. 7–9 and §3.5, p. 19 (`langlands-shelstad-1990-descent`).

## Slices and classes

Use the [raw matching convention](Matching.md) with full source stabilizer and the discriminant quotient in the factor. Write $\Phi_f(p)$ for `sum`, the transferred sum at a strongly ambient-regular auxiliary point $p$, and $\Phi^{st}_g(p)$ for `stable`, the stable integral with the chosen representatives. An empty transversal gives zero. Both the ambient and the smaller matching problems use `SimultaneousTransfer.LocalMatching`, which includes the measure compatibility, factors and a transversal on each row.

A `Slice` uses a [semisimple point](../SimultaneousTransfer/Source.md) $\epsilon$ with a smooth affine model of its full centralizer and an isomorphism of the smaller group with the neutral component. Its map sends $x$ to $j(x)\epsilon$, where $j$ includes that component. For ordinary transfer take the automorphisms trivial and the source characters trivial. The formulas apply in twisted coordinates whenever the same comparison hypotheses hold.

A `Chart` near a target class parameter $t$ uses a target slice and finitely many source slices indexed by $i$. As in §1.5, different indices can have the same source point. A row $p$ sufficiently near $t$ has a smaller row $q(p)$ near the identity upstairs on the auxiliary centralizer. The projection of $p$ is geometrically conjugate to the target slice image of the projection of $q(p)$. The chart requires $q(p)$ to tend to the identity as the parameter tends to $t$. The bijection `classes` writes an ambient source transversal as a disjoint union of the smaller transversals, sending $x$ in branch $i$ to $j_i(x)\epsilon_i$. A branch absent for a given Cartan subgroup contributes an empty sum, incorporating the indicator in (1.5.1).

## Factors and orbital integrals

Write $a_i(p,x)=\Delta(p,j_i(x)\epsilon_i)$ and $b_i(p,x)=w(p)\Delta_i(q(p),x)$ for the raw factors, allowing a common nonzero transport multiplier $w(p)$ for the auxiliary lifts. `Relative` requires nonvanishing and

$$
 a_i(p,x)b_i(r,y)=a_i(r,y)b_i(p,x)
$$

throughout each branch, including across Cartan subgroups. This is the comparison used after Theorem 1.6.A. Here the smaller coordinates are centered at the identity, so the comparison must also account for the central translation of §3.5 when using those factors. The branch constant can absorb its fixed scalar.

The first assertion gives units $c_i$ with $a_i=c_i b_i$. For a test $f$ and tests $h_i$ satisfying $O_{j_i(x)\epsilon_i}(f)=O_x(h_i)$ near $t$, it gives (1.7.1) in the form

$$
 \Phi_f(p)=w(p)\sum_i c_i\,\Phi^{(i)}_{h_i}(q(p)).
$$

The left side here uses the chart's ambient representatives. `Restricts` imposes only the individual orbital identities. `Lifts` asks that every stable test $k$ on the smaller auxiliary space admit an ambient test $g$ with $\Phi^{st}_g(p)=w(p)\Phi^{st}_k(q(p))$ near $t$. `AtIdentity` is the local equation (2.1.2) in auxiliary coordinates for the smaller problem, with the neighborhood allowed to depend on the test. Given these inputs and the relative comparison, the second assertion gives a match near $t$ in normalized rows. All neighborhood assertions on rows use the pullback of the neighborhood filter along the indicated parameter or point map.

## Gluing

`Parameters` uses an invariant source parameter in $S$ and a stable target parameter in $T$. A map $T\to S$ must identify the two values on matching pairs and have compact inverse images of compact sets. Several target parameters can lie over one source parameter. Thus compact support on the source bounds the target parameters where the matching sum can be nonzero. When $T$ is zero-dimensional, [stable cutoffs](../SimultaneousTransfer/StableCutoff.md) allow gluing on this compact set. The last assertion gives `∀ f, ∃ g, Matches A.A f g` if every parameter has the indicated local data or has only empty matching loci nearby. This is the localization argument of §§2.2–2.3 with a supplied parameter space. The statement does not construct the charts, prove Theorem 1.6.A, or establish the orbital restriction, lifting and identity transfer hypotheses for arbitrary endoscopic data.
