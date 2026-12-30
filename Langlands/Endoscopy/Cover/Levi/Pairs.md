# Torus characters and genuine Levi representations

`Langlands.Endoscopy.Cover.LeviPairsStatement` isolates the formal assignment
suggested in Kaletha, *On L-embeddings and double covers of tori over local
fields*, Amer. J. Math. **148** (2026), Remark 6.4.6, pp. 1284–1285.
Fix the torus throughout. Write $S\xrightarrow{j}M\xrightarrow{q}A$ for
the maps on points, with $A$ the points of the abelianization. The four
extensions have the following roles.

| Extension | Total group | Base | Root data in the application |
| --- | --- | --- | --- |
| `U` | $X$ | $S$ | internal roots $R(S,M)$ |
| `B` | $Y$ | $A$ | $R(M_{\rm ab},G)$ |
| `V` | $Z$ | $S$ | full roots $R(S,G)$ |
| `L` | $E$ | $M$ | pullback of `B` |

The homomorphism $g:E\to Y$ lies over $q$ and preserves signs. The map
$m:X\times_A Y\to Z$ uses the first pullback of the remark, with the
internal extension first. For each genuine $\chi$ of $Y$ the character
comparison is supplied as an equivalence $d_\chi$ from genuine characters of
$Z$ to those of $X$ satisfying

$$\theta(m(x,y))=d_\chi(\theta)(x)\,\chi(y).$$

This is the input from the Cartesian comparison and diagonal quotient. The
other input $h_\chi$ is the equivalence on representation classes that pulls
back from $M$ and tensors with $\chi\circ g$. Only the indicated group maps,
equivalences, formulas and topological exactness of `B` are required here.

Let `rule` be a partial assignment from genuine characters of $X$ to classes
on $M$. Partiality allows the conditions on pairs in the remark. We require
explicitly that twisting an eligible character by the restriction of
$\delta\circ q$, for an ordinary continuous character $\delta$ of $A$,
preserves eligibility and twists the output by $\delta\circ q$. This is the
compatibility needed for descent. The suggested representation construction
in §4.3 is outside this implication. Only the rule for the fixed torus in
$M$ enters the calculation, so no rule for the ambient group is used.

For $\chi,\psi$ there is a unique such $\delta$ with
$\chi/\psi=\delta\circ p_B$. Comparing the product formulas on a lift of
$q(j(p_U(x)))$ gives

$$d_\psi(\theta)(x)=d_\chi(\theta)(x)\,\delta(q(j(p_U(x)))).$$

Consequently applying `rule` to $d_\chi(\theta)$ and then $h_\chi$ is
independent of $\chi$, including its domain of definition. If one choice
is eligible there is a unique genuine output working for every choice.
If the starting rule is injective on its domain, equality of two genuine
outputs implies equality of the full torus characters. This last conclusion
is conditional even with $S$ fixed.
