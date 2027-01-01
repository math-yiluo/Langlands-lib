# Uniqueness of continuous extensions of a torus inclusion

`Langlands.Group.MatrixTorusExtension.UniquenessStatement` gives uniqueness up to conjugation for the torus inclusion in `ExtensionStatement`. It uses the same hypotheses on the groups and tori.

Let $Y,Y_1$ be finite free abelian groups and $T(Y)=\operatorname{Hom}(Y,\mathbb C^\times)$. Take two charts `IsChart H j` and `IsChart H₁ j₁`. Thus each group is an algebraic complex matrix group, connected in the usual topology, with no nontrivial normal subgroup consisting of unipotent elements. Each torus map is injective, has self-centralizing image in its group, and becomes diagonal with lattice weights after a change of basis. A root is a nonzero weight for which there is an injective polynomial homomorphism from the additive complex line into the group, with torus conjugation acting on the parameter by that weight (`DiagonalTorusLie.IsCurveRoot`).

Let $f:Y_1\to Y$ be surjective and map the roots of $H_1$ bijectively to those of $H$. Write $b(z)=j_1(z\circ f)$. For each $w_1\in H_1$ normalizing the image of $j_1$, assume there is $w\in H$ such that for every $z\in T(Y)$ some $z'\in T(Y)$ satisfies both
$$
w j(z) w^{-1}=j(z'),\qquad w_1 b(z) w_1^{-1}=b(z').
$$

Suppose $i,k:H\to\mathrm{GL}_{n_1}(\mathbb C)$ are continuous injective group homomorphisms with images in $H_1$ and $i(j(z))=k(j(z))=b(z)$ for all $z$. Then there is a single $u\in H_1$ such that
$$
i(x)=u k(x) u^{-1}\quad\text{for all } x\in H.
$$

This is a derived comparison for the matrix formulation of dual group inclusions. `ExtensionStatement` provides a particular extension with central generation and compatibility with normalizers. The comparison concerns arbitrary continuous injective extensions, including those given only on complex points. It assumes neither algebraicity of the two maps nor central generation by their images. The algebraic model for the comparison is `Cover.unique`, which compares a homomorphism of group schemes with the first-factor restriction of a central isogeny.
