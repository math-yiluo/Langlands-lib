# Residual transfer in the product coordinates of a proper Levi

`Langlands.Endoscopy.Tempered.ResidualSlotStatement` supplies the residual factor in the comparison of paired extensions. The source calculation is AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 6.3.1(1), pp. 106–107. The connected restriction and grouping of fixed occurrences are motivated by §D.2, pp. 181–182. The formulation here includes a change of coordinates and a separate endpoint.

Let $H$ be the residual factor, with measure $\mu$, automorphism $\eta$, Whittaker subgroup $N$ and character $\psi$. The fixed classes are represented by admissible $\pi_d$, with weights $c_d$. The predicate `IsResidualSlot` specifies the following alternatives.

* In residual degree zero the connected group is trivial. There is one class, of dimension one and weight one. A test $f$ has matched value $\int_H f\,d\mu$. In particular this convention allows an arbitrary mass on the trivial group. It involves no division by the formal component index of $\mathrm O_0$.
* In positive degree the residual parameter is tempered with zero Arthur element. A topological group isomorphism $\beta$ identifies $H$ with the identity component in the packet table, transports the Haar measure and intertwines the two automorphisms. The residual Whittaker subgroup maps into $N$ over $\beta^{-1}$ and the characters agree there. Each $\pi_d$ is equivalent to the pullback of the corresponding fixed class. Its weight is the grouped weight of `ResidualNormalizationStatement`. The relation on tests is the pullback of `ResidualMatch`, which must have a value on every test. The restriction, splitting and genericity hypotheses of `ResidualNormalizationStatement` are retained, including the alternative for the outer involution.

Assume ECR2 at the strictly smaller tempered residual parameter and the further `TensorRelation` hypotheses for any allowed sizes other than one. Then the matched relation is total, all $c_d$ are nonzero, and there exist units $p_d$ and extensions $T_d$ intertwining $\eta$ such that

$$
\sum_d c_d p_d\operatorname{tr}\bigl(\pi_d(f) T_d\bigr)=z
$$

whenever $f$ has matched value $z$. Every Whittaker functional on $\pi_d$ is fixed by $p_d T_d$. In positive degree the calculation transports the paired operators by the representation equivalences and tests by $\beta^{-1}$. In degree zero the identity extension gives the character of a one-dimensional trivial representation. No comparison with an ambient even orthogonal index is made at this stage.
