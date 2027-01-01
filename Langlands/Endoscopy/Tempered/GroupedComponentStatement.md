# Components for GL factors with reducible tempered parameters

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §D.2 pp. 181–182 takes a proper parabolic and a tempered Levi parameter. One GL factor can itself contain several irreducible constituents. This is a derived calculation with the block presentation of pp. 20–21 and the signed action underlying §§1.7 and 1.10. It concerns the component coordinates of a signed word, conditional on the parameter data below. It does not realize the normalizer or identify an intertwining operator.

`GroupedLevi B x` gives a residual key $y$, ordered multisets $X_j$ of irreducible classes and a numerical proper Levi for $x.G$. Its residual group is $y.G$ and its ordered widths are $n_j=\dim X_j$, starting next to the residual group. Thus the split even endpoint condition applies to the entire adjacent factor. With $P=B.P(x)$, $R=B.P(y)$ and $X=\sum_jX_j$, the block equation is
$$P.\mathrm{blocks}=R.\mathrm{blocks}+X+X^{c\vee}.$$
Here the involution on multisets acts on every element, including repetitions.

For a class $b$, `atom P b` is the basis vector of one chosen good occurrence with that label, or zero if there is none. `slot P X` sums these vectors over $X$. `readResidual P R` sends each residual basis vector to the atom for its label. For a flip function $f$ with values in $\mathbf F_2$ and residual vector $s$, `vector` is
$$v(f,s)=\mathrm{readResidual}(s)+\sum_j f(j)\,\mathrm{slot}(P,X_j).$$

`GroupedComponentStatement` assumes a tensor catalogue, packet coordinates, matrix presentations of both keys and temperedness at $x$. It states that the residual parameter is tempered, its degree strictly decreases, and each positive GL width strictly decreases with every constituent having Arthur dimension one. For a class in the ambient parameter, good type is equivalent to having a good occurrence. At every such occurrence the chosen atom has the prescribed generator class in the full quotient. The slot vector is invariant under conjugate duality. Residual transport descends to a linear map of the full component quotients, where it agrees with padding by any label-preserving embedding.

Finally let $(\sigma,d)$ be a width-preserving signed permutation fixing the tuple, with output $j$ reading input $\sigma j$ and applying duality if $d(j)=1$. Then for any further flip function and residual vectors,
$$v(d+f\circ\sigma,s+s')=v(d,s)+v(f,s').$$
This last equality already holds for the chosen representatives. The quotient uses both equal-occurrence and central relations. In particular the descent assertion includes the central relation even if the ambient and residual multiplicities differ.
