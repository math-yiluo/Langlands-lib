# The component map on the generic cameral torus

Let $K$ be algebraically closed, $R=K[[t]]$ and $F=K((t))$. Fix a reduced based root datum with character lattice $X$, cocharacter lattice $Y$ and Weyl group $W$, in good characteristic. Suppose the cameral algebra $C$ of an arc is finite free of rank $|W|$ and the generic comparison from its normalization $B$ to $F\otimes_R C$ is injective. A free toral point determines the inertia homomorphism $\pi:I\to W$ and the field $L$ fixed by its kernel. Take a compatible branch $r:B\to\mathcal O_L$ and a residue map $s:\mathcal O_L\to K$ such that $s\circ r$ is fixed by $\pi(I)$.

`CameralQuotientStatement` asserts that $L/F$ is finite Galois and that there is a unique surjective homomorphism from the generic fixed Weil points for $C$ and $X$ to $Y_I$ satisfying both conditions below.

* In any tame coordinate with compatible primitive rotation, a point maps to the class of $m\in Y$ exactly when its character at `genericBranch` satisfies `tameRepresents` for the functional $\langle -,m\rangle$. This is the norm formula, testing the valuation and the leading coefficient on the kernel of the cyclic sum.
* The kernel consists of points whose pullbacks along normalization extend to integral fixed Weil points for $B$ with special evaluation at $s\circ r$ in the identity component of $\operatorname{Spec} K[X_I]$.

This is the application of tame torus descent to the cameral root datum for the component computation of Ngô, §3.9. The target uses integral coinvariants for the contragredient Weyl action. Comparison with a geometric Picard functor requires further identification of the integral subgroups and their connected components.
