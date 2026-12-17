# Realizing the kernel refinement of a component lattice

`Langlands.Ngo.Counting.latticeChoice` proves
[`LatticeChoiceStatement`](LatticeChoice.md). Write $P=G(\bar k)$, let
$\sigma$ be geometric Frobenius on $P$, and write $[x]$ for the image of
$x$ in the coinvariants $P_\sigma$.

## Extending the character

By `pointComponents`, the component projection $c:P\to B$ is surjective
and equivariant for the Galois action. Evaluating this action at geometric
Frobenius gives an automorphism $\sigma_B$ with $c\sigma=\sigma_B c$.
By `neutralPoint`, every element of $\ker c$ has finite order and the map
$h\mapsto h(\sigma h)^{-1}$ takes $\ker c$ onto itself.

The surjectivity of this last map and finite generation of $B$ allow us to
apply [`coinvariantExtension`](../../GroupTheory/CoinvariantExtension.md).
It gives an extension of $\kappa:(P_\sigma)_{\rm tors}\to D$ to all of
$P_\sigma$ with finite order and finite image.

## Refining the given lattice

Now take **any** finite-order extension $\chi$. The lemma `twistPullback`
shows that $\psi(x)=\chi([x])$ has finite order and is invariant under
$\sigma$. Indeed, precomposition with the quotient map is a homomorphism
of character groups (`MonoidHom.compHom'`), so it preserves finite order.
Also $x(\sigma x)^{-1}$ belongs to the image of `twistChange σ`, whence
$[x][\sigma x]^{-1}=1$. This step uses only the finite order of $\chi$.

Apply [`componentLattice`](../../GroupTheory/ComponentLatticeProof.md) using
torsion of $\ker c$ and the given component lattice $L(\bar k)$. Its
character-kernel clause gives a component lattice
$$
A=L(\bar k)\cap\ker\psi
$$
of finite index in $L(\bar k)$. The theorem
[`discreteLattice`](DiscreteLatticeProof.md) realizes $A$ as the exact
geometric image of a discrete subgroup scheme $L'$ over $k$. Substituting
$L'(\bar k)=A$ gives the lattice and index claims, and the intersection
formula gives $L'(\bar k)\subseteq L(\bar k)$.

## Representing both quotients

* [`latticeGroupExistence`](LatticeGroupExistenceProof.md) applied to $L'$
  gives a finite type commutative group scheme representing $G/L'$.
* [`latticeRefinement`](LatticeRefinementProof.md) uses the finite-index
  inclusion, quasi-compact geometric stabilizers and the given quotient
  $\pi:X\to Y$. It gives a representative $\pi':X\to Y'$ for $X/L'$
  and a unique $r:Y'\to Y$ with $r\circ\pi'=\pi$. For this $r$ the same
  theorem gives finiteness, étaleness and surjectivity. Its transfer
  statements give local finite type and quasi-compactness of $Y'$ over $k$
  from those of $Y$. The proof retains the implication from separatedness
  of $Y$ to separatedness of $Y'$ without assuming either one.
