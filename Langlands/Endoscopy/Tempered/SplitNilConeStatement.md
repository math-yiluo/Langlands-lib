# A complete finite family of split nilpotent orbital distributions

`Langlands.Endoscopy.SplitBC.SplitNilConeStatement` concerns the split symplectic and odd special orthogonal groups of rank $n$ over a $p$-adic field of universe level zero with specified topological data. Write $G$ for the group of points, $Y$ for its matrix Lie algebra, and $X$ for a torus conjugate of the sum of the negative simple root vectors. The action is conjugation.

Use the module topology on $Y$ and Borel measurable spaces on $Y$, $G$, $H=G_X$ and $H\backslash G$, with measurable multiplication on $H$. Fix two-sided Haar measures on $G$ and $H$ and a compatible quotient measure $\nu$.

For any index type $I$ there are a continuous adjoint action, a finite regular index type with a distinguished index, and a `CharacterGerm` with the following properties.

* Its dimension is $2n^2$, and all regular terms have square homogeneity of that dimension. The distinguished term is the orbital integral of $X$ for $\nu$, and all other regular terms satisfy `OtherRegular` relative to $X$ and the given group measure.
* The lower terms satisfy `OtherNilpotent` relative to $X$ and are square homogeneous in their respective dimensions.
* The nilpotent cone is closed and covered by a finite family of orbits. For every representative in this cover a regular or lower term is invariant, is supported on the orbit closure and has support containing the orbit.

This combines orbit finiteness and convergence with the construction in `SplitFiniteConeStatement`. It supplies the orbital family for the character comparison motivated by [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3). It makes no assertion about the coefficients of a specific representation.
