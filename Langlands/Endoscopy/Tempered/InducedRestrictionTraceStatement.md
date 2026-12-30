# Connected trace of a family of normalized self-intertwiners

`InducedRestrictionTraceStatement` gives a derived source calculation for Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It combines the ordinary equation of Theorem 1.8.1(1), p. 27, the order of composition in §1.10, p. 30, and the generic-action and connected-test conventions in Appendix D.2, pp. 181–182. The distinction between one and two pieces is a way to implement heredity and the restriction in Remark D.2.2.

Let $A$ be a parabolic model with Levi $M$ for a nonarchimedean locally compact, Hausdorff, totally disconnected group $G$. Let $H$ be an open subgroup of nonzero index $m$, equipped with the restricted Haar measure. Fix Whittaker data $(U,\chi)$ with $U\le H$ and $(N,\xi)$ on $M$. For a finite inducing family $\pi_b$, take `ParabolicModel.Operator` data at a common lift. Each operator consists of the normalized map to the translated induction and the extension back on the inducing space, including the pairing. Assume precomposition by this extension fixes all inducing forms.

## Geometry and comparisons

`InducedRestriction.Geometry` and `Smooth` specify two cases. Both use the closedness, compact covering, character and heredity hypotheses of `InducedWhittaker.Cells` and smoothness of the inducing representation pulled back to the relevant parabolic.

* With `two = false`, use the full parabolic and put $d=1$.
* With `two = true`, require $m=2$ and the parabolic contained in $H$. Use the intersection parabolic with projection `project` and original half modulus restricted by `half`. Require an involution outside $H$ preserving the Whittaker data whose coset together with $H$ covers $G$. Put $d=2$.

`Comparison` is required for every inducing representation admitting a nonzero form. It asks for a `GenericRealization` of the unpaired normalized operator at the same representative. The source and translated Jacquet values use the same inducing form and satisfy the ordinary Whittaker equation. In the full case `CellEquations` compares all nonzero forms on a common cell. In the two-piece case `Inside` asks for one nonzero form and a cell with long representative in $H$. The analytic hypotheses include smoothness, closedness, the open embedding and openness of the indicated character kernel. The exceptional equation involving an additional translation is outside this statement.

## Conclusion

Assume $d\sum_b\dim\operatorname{Wh}_{N,\xi}(\pi_b)=m$. The induced representations and their restrictions are admissible, with chosen finite irreducible splittings on $H$ and multiplicity at most one for Whittaker forms on each irreducible occurrence. The conclusion gives

$$
\dim\operatorname{Wh}_{U,\chi}(I_A\pi_b)=d\dim\operatorname{Wh}_{N,\xi}(\pi_b)
$$

for each index, invariance of every full induced form under the paired self-map and `WhittakerRestriction.ConnectedTrace`. In particular the trace on zero-extended tests has the restricted character expansion with denominator $m$, fixes every generic copy, and has total normalized generic coefficient one. The dimension notation denotes `Module.finrank`. The finite splittings and multiplicity bound imply finiteness of the relevant spaces. The equality on the endoscopic side is a separate issue.
