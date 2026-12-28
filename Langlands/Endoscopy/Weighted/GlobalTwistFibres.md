# Based point counts from the full twist groupoid

Let $G$ be a finite type commutative group over the finite field $k$ acting on a finite type scheme $X$. Fix an isomorphism from its geometric Frobenius coinvariants to a finite abelian group $S$ in multiplicative notation. For sets $U_l$ indexed by $l\in S$ and a category $D$, `Decomposes` requires an equivalence
\[
 \operatorname{SchemeTwists}(G,X)\simeq
 \operatorname{Discrete}\left(\coprod_{l\in S}U_l\right)\times D
\]
whose first index on every object is the image of the twisting element. The assertions below use this decomposition as an input.

## Individual counts

Suppose the $U_l$ are finite and $D$ is a finite groupoid. Let $n=|S|\cdot\#G^\circ(k)$. The groupoid `copies` is a product with the discrete category on a finite ordinal. In particular the mass of $n$ copies of $D$ is $n$ times the mass of $D$, by the constant-weight product formula.

For any section of geometric points over components, `counts_of_decomposition` computes each twisted fixed-point count as
\[
 |U_l|\cdot\operatorname{stableCard}(\operatorname{copies}(n,D)),
\]
where $l$ is the image of the component under the map to $S$. Indeed `fixed_card` of `TwistClassMass` supplies the factor $n$. The remaining class mass is $|U_l|\operatorname{stableCard}(D)$ by `classMass_of_labels`. The section property identifies the two descriptions of the twist index.

## Chamber fibres and stable trace

Let $H$ give finite labels with unit coefficients on the chamber cells. For a base chamber $P$, face data $L,Q$, lattice $\Gamma$, class map $i$ and truncation parameter $\xi$, `tags` at $l$ consists of a hit index together with a compact orbit label. The hit index uses heights based at $P$ and imposes $i(c)=-l$ on the class $c$.

Take these tags for $U_l$. Suppose $X$ is separated, the prime and coefficient hypotheses for `stableTrace` hold, and the residual groupoid satisfies
\[
 |S|\cdot\#G^\circ(k)\cdot\operatorname{stableCard}(D)=b q^r H.\mathrm{factor}.
\]
Then `points_of_decomposition` constructs twisted point counts for the based cells with trivial character, with trivial Fourier coefficient equal to the image of the stable trace under the chosen coefficient isomorphism.

For the point fibres at $l$, take $|U_l|$ copies of the already scaled residual groupoid. A bijection of the finite ordinal with $U_l$ supplies the equivalence required by the labelled fibre construction. The two applications of the formula for copies give the required residual mass and the fixed-point cardinality. Now apply `TwistAverage.points`, using surjectivity of the map from components to twist classes. This realizes the counts with the full automorphism denominators of $D$.
