# Proof of the split rank bound from Frobenius on geometric points

`Langlands.GroupScheme.frobeniusSplitRank` proves
`Langlands.GroupScheme.FrobeniusSplitRankStatement`. Let $G$ be the given
smooth affine group over the finite field $k$ of order $q$ and characteristic
$p$. Let $K$ be an algebraic closure of $k$. The given coefficient automorphism
agrees with arithmetic Frobenius $\phi$ because both send $a$ to $a^q$.

## Restriction to the neutral component of the closure

The proof uses a restriction argument three times. Suppose $f:X\hookrightarrow Y$
is an injective homomorphism commuting with the specified actions. Pull back
$H\le Y$ along $f$ and compose the resulting map into $H$ with $\pi$. This
preserves the $p$-primary kernel condition by injectivity and the Frobenius
condition by equivariance. Suppose that for some positive integer $n$ every
$x\in H$ has $x^n$ in the image of $f$. To hit a given tuple of units, take
an $n$-th root coordinatewise, lift this root to $x\in H$ by surjectivity,
and lift $x^n$ through $f$. Thus the restricted map stays surjective
(`restrict`).

First use the equivalence `baseChangeCoeffEquiv` to work with rational points
of $G_K$. Next use `exists_closure` from `FrobeniusSplitRankClosure` to
obtain a smooth closed subgroup $D\hookrightarrow G$ over $k$ whose geometric
image on points is the Zariski closure subgroup of $H$. Pull back to $D_K(K)$.
In both steps one can take $n=1$. The lifted subgroup is dense by
`dense_of_closure`.

Finally put $E=D^\circ$. In `neutral_powers`, take $n$ to be the order of the
finite group of rational components of $D_K$. Every $n$-th power belongs to
the kernel of the component projection. Compatibility of the identity
component with field extension identifies this kernel with the image of
$E_K(K)$. Apply `restrict` again and use `dense_of_open` for the open and
closed inclusion of the neutral component.

## Solvability and the rank inequality

Let $H'$ be the resulting dense subgroup of $E_K(K)$. Its map to the product
of units has $p$-primary kernel and abelian image. By `solvable_closure` from
`FrobeniusSplitRankPoints` the points of its Zariski closure form a solvable
group. Density puts all of $E_K(K)$ in this group. The criterion for
solvability over an algebraically closed field and reflection under base
change prove solvability of $E$ (`solvable_of_dense`).

Now `dense_rank` from `FrobeniusSplitRankTorus` applies to $E$ and $H'$.
Frobenius fixes all geometric characters, so the torus quotient by the
unipotent radical splits. Counting $(p+1)$-torsion in products of units
bounds $|I|$ by the dimension of this quotient, including when $K$ and
$\Omega$ belong to different universes. Invariance of split rank under this
unipotent quotient gives $|I|\le\operatorname{splitRank} E$. The composite
$E\hookrightarrow D\hookrightarrow G$ is a closed immersion, and
`splitRank_le_of_isClosedSubgroup` finishes the proof.
