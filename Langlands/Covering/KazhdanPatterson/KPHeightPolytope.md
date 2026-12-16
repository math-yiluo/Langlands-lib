# Volume of a polytope of heights

The construction isolates the geometric reason for the vanishing in Mezo, *Matching of weighted orbital integrals for metaplectic correspondences*, Lemma 2, p. 486. It applies to any real height function $h$ on subsets of a finite index set $I$ with $h(\varnothing)=0$.

For each ordering, assign coordinate $h(S)-h(S\setminus\{i\})$ to the first index $i$ of each nonempty final segment $S$. `IsVertex` makes this assignment recursively. These points have coordinate sum $h(I)$. `heightVolume` takes the Lebesgue volume of their convex hull after dropping one coordinate $o$. This fixes the volume normalization in the hyperplane of given total. The hull is compact since each coordinate takes only finitely many values.

Adding $\sum_{i\in S}a_i$ to the height of every $S$ translates each point by $a$, preserving the volume. Suppose instead that $P$ is a nonempty set of indices omitting $o$ and

$$h(S)=h(S\cap P)+h(S\setminus P)$$

for every $S$. Removing a first index outside $P$ leaves $h(S\cap P)$ unchanged. Removing one inside $P$ decreases that height by the corresponding coordinate. Induction gives coordinate sum $h(P)$ on $P$ for every ordering. The projected hull lies in a proper affine hyperplane, which has Haar measure zero. This proves `heightVolume_zero_of_split`.
