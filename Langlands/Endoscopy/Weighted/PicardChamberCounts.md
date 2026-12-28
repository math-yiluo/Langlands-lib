# Chamber counts for a degree-zero Picard quotient

Fix a Levi block with chamber cells and finite labels $H$ of unit coefficient, a base chamber $P$, a lattice $\Lambda$ in the relative space at the top, and a class assignment $i$ into an abelian group $S$. Let $k$ be finite and $G$ a finite type commutative group over $k$ with its geometric Frobenius coinvariants identified with $S$. Fix a complex scalar $c$, a real parameter $v$ for the reference volume, an exponent $r$ and a predicate $F$ on complex numbers. We use the prime and coefficient isomorphism $j$ of the stable trace calculation.

`InvariantCut.QuotientCounts` is a geometric hypothesis. At each parameter in general position for the top of the row, project to the relative space. Require a separated finite type scheme with an action of $G$, a finite groupoid $W$, and three properties.

* The full twist groupoid decomposes as the product of the discrete tags and $W$, preserving the twist index. The tags include all twists, all hits for the projected parameter with the specified based heights and lattice, and all attached labels.
* The mass satisfies
  \[
  \#G^\circ(k)\,\operatorname{stableCard}(W)=c v |k|^r H.\mathrm{factor}.
  \]
* The image by $j$ of the stable trace satisfies $F$.

## Based counts

`QuotientCounts.based` assumes $\Lambda$ has a lattice basis. The empty face represents the top because its Levi roots are the entire row and their central space is the top flat. The quotient group $S$ is finite by the geometric component calculation, and the lattice basis gives discreteness. Use the trivial character of $S$. Multiplying the residual equation by $|S|$ gives the hypothesis of `points_of_decomposition` in `GlobalTwistFibres` with coefficient $c|S|v$. Its trace identity transfers $F$ to the trivial Fourier coefficient of the constructed point counts. This proves `BasedCounts` with the same group and base chamber at every general position.

## Picard specialization

For a rigidified Picard representation with smooth affine original group and geometrically connected marking group, assume component coordinates for an action $m$ and Frobenius-stable generators as in `PicardDegreeTwists`. Use the degree-zero subgroup and `twistIndex` with $S$ the kernel of the integral degree map. The component calculation supplies quasi-compactness of this subgroup.

Let $E$ be elliptic relations for a center presentation $Z$ with equations equal to the cocharacter relations of $m$. By `card_degree_kernel`, $|S|=E.\mathrm{order}$. By `component_index` this order also equals the index of the annihilator of the saturation of the bottom relations in the annihilator of the equations of $E$. Substitution gives `based_of_picard` with coefficient $c\,E.\mathrm{order}\,v$ and the required annihilator index as twist order. Thus the order is supplied by the twist calculation itself. Constructing the quotient decomposition, computing the residual mass and verifying the predicate on traces remain inputs.
