# Open-cell sections in the symmetric term

Let $W$ be a word of supercuspidals with positive total rank and symmetric
block shape $B$. Write $I$ for its normalized induction and $I'$ for the
induction of the reversed word. The term of the GL complex at the cuts of
$B$ is normalized induction of the normalized Jacquet module of $I$ for
$C = \operatorname{shape}(B.\mathrm{cuts})$. This shape equals $B$. We keep
$C$ explicit in the projection to agree with the concrete term of the complex.

`CuspidalWord.OpenSupport` says that a vector of $I$ vanishes off $PwP$,
where $P$ is the upper block parabolic and $w$ reverses the blocks, preserving
the order within each block. Symmetry of the shape makes this the open double
coset. `CuspidalWord.OpenValues` says that at each group element the value of
a section in the term is the Jacquet class of some such vector. The representative
may depend on the group element.

`CuspidalOpenCellStatement` assumes a continuous field involution, finite
length of $I$, a tensor action $A$ implementing the pinned involution on the
Levi, and two invertible twisted intertwiners $S,T$ on $I,I'$. On evaluation
at the identity they act by $A$ and $RAR^{-1}$, respectively, where $R$
reindexes the tensor factors by reversal. It asserts the existence of a
$G$-map from $I'$ into the term that intertwines $T$ with its unsigned
operator induced by $S$. The image contains all sections satisfying
`OpenValues`.

This is an internal step toward `CuspidalReversalStatement`. The open double
coset in the geometric lemma supplies the reversed order of the inducing
data. The additional equivariance is needed for `GLComplex.compare_reversed`,
which accounts separately for the orientation sign on cuts. Surjectivity
after projection to the terminal quotient is a further condition of that
comparison.
