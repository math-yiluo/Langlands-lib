# Chamber points from masses of individual hits

Let a commutative group scheme $G$ act on $X$ over a finite field $k$. Take both schemes quasi-compact and locally of finite type, with $X$ separated for the stable trace comparison. Let $C$ be `SchemeTwists` for this action, the groupoid of twisted geometric points with changes of trivialization. Fix an identification of the Frobenius coinvariants of the geometric group with the additive twist group $S$. Write $N$ for `neutralOrder k G k`.

For an invariant labelling $w$ of $C$, `labelledMass` at $z$ is
$$
  N\sum_{[x]\, :\, w(x)=z}\frac{1}{|\operatorname{Aut}_C(x)|}.
$$
Suppose the labels form $\coprod_{l\in S} T_l$, with each $T_l$ finite, and the first coordinate is `indexWeight`, the class of the twisting element. `labelledPoints` takes $|S|N$ copies of $C$ and restricts to the labels with first coordinate $l$. By `WeightedPointFibres`, the mass at $p\in T_l$ is $|S|$ times `labelledMass` at $(l,p)$. Its sum over $p$ is $|S|N$ times the groupoid mass at $l$. By `fixed_card` of `TwistClassMass` this equals the fixed-point count for every representative of the given class. Projecting any section of the component map to the coinvariants therefore gives `FixedCounts`.

For chamber cells $A$ take $T_l$ to be `A.Index` at $l$. A hit $p$ consists of a class $c$ with $i(c)=-l$, a cell $j$ in that class, and a lattice translate landing in the sampled face body. `HitLabelling` requires that the label be invariant with the stated first coordinate and that
$$
  \operatorname{labelledMass}(w,(l,p))=b q^r A.\operatorname{mass}(c,j).
$$
This is a condition on each hit, allowing different automorphism groups. The labelled points then have precisely the residual masses of `TwistedCellCounts` at trivial character and coefficient $b|S|$.

`points_of_masses` takes the finite Fourier coefficients of the cardinalities of these groupoids as the character traces. Fourier inversion gives the required sums at each twist. The projection of the component group to $S$ is surjective, so `TwistAverage.stable` identifies the trivial coefficient with the stable trace transported to $\mathbb C$ by the given field isomorphism, under its hypotheses on the characteristic and the prime $\ell$.

`InvariantCut.based_of_masses` uses the empty face at the top of a Levi row. Its face space is the center of the row. The twist group is finite by its identification with the coinvariants, and a lattice basis gives discreteness for the hit counts. Given such a labelled action for every general parameter, with a specified property of its stable trace, applying the preceding construction at each projected parameter gives `BasedCounts` with that property. Constructing the actions and proving the mass and trace hypotheses are separate geometric inputs.
