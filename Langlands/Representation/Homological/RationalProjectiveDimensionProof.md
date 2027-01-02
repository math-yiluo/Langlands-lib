# A uniform bound for smooth representations of rational points

`Langlands.SmoothRep.rationalProjectiveDimensionStatement` proves `RationalProjectiveDimensionStatement` from `Langlands.Representation.Homological.RegularResolution`. For each connected reductive group $G$ over a nonarchimedean local field $k$ it gives a finite bound on projective dimension in the ambient category of smooth complex representations of $G(k)$. It applies to all objects in `SmoothRep.{0,u,max u v}`, with $k$ in `Type u` and $v$ arbitrary. The statement's motivation is described in `RegularResolution.md`. The proof here derives the bound from flags of additive subgroups in a matrix algebra.

## The matrix action

The group scheme is affine and smooth, hence locally of finite type over the field. The Library theorem `GroupScheme.affineLinearEmbeddingStatement` supplies a closed linear embedding into $\mathrm{GL}_N$. With the rational-point topology in the statement, `MatrixRepresentation.isClosedEmbedding_rationalMatrix` makes the resulting homomorphism $\rho$ a closed embedding of topological spaces. `rationalPoint_isTopologicalGroup`, `rationalPoint_t2Space` and `rationalPoint_totallyDisconnectedSpace_of_localField` provide the group and separation hypotheses.

`Flag.closedLinearBound` treats any such closed matrix group. On $E=M_N(k)$ let $g$ act by left multiplication by $\rho(g)$. This action is continuous and commutes with scalar multiplication by $k^\times$. For the identity matrix $a$, the map

$$
  g\longmapsto (g a,g^{-1} a)=(\rho(g),\rho(g)^{-1})\in E\times E
$$

is a closed embedding. Indeed `Units.isClosedEmbedding_embedProduct` records a unit and its inverse, and the opposite factor is homeomorphic to $E$. This argument retains the action of central scalars. It requires neither a splitting hypothesis on $G$ nor a central character of the representation.

## The resolution and the bound

`Flag.matrixContraction` chooses $r\ne 0$ with valuation less than one. The powers of $r$ tend to zero by `Valued.tendsto_zero_pow_of_v_lt_one`. Continuity of scalar multiplication and compactness give uniform contraction on any compact subset of $E$. The additive group $L_0=M_N(\mathcal O_k)$ is compact, open and preserved by multiplication by $r$ in the sense $rL_0\subseteq L_0$.

`Flag.StableLattice.bound` now gives the common bound

$$
 d=[L_0:rL_0].
$$

Here is how the auxiliary modules give the result.

* `StableLattice` uses compact open additive subgroups $L$ with $rL\subseteq L$ as vertices. Strict flags are strictly increasing lists for which $rM\subseteq L$ for every earlier $L$ and later $M$. Multiplicativity of indices bounds their length by $d$. `LatticeAction` proves compactness and openness of the stabilizers using the identity matrix as the test vector.
* `FlagBoundary`, `FlagPrism` and `FlagContraction` show that the alternating deletion complex on strict flags with coefficients in any given representation is exact, including the augmentation. On the finite support of a cycle, successive joins with contracted copies of a common upper bound give a filling, from which repeated vertices are projected away.
* `FlagProjective` lifts morphisms through epimorphisms using sections equivariant under compact vertex stabilizers, proving projectivity of all positive-length terms. `FlagDimension` shifts dimension along the short exact sequences of cycles, using the vanishing beyond length $d$.

All choices determining $d$ precede the choice of the representation. No optimality or finite generation of the projective terms is asserted.
