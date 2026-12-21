# Components and the index of fixed lifts

`Langlands.Stabilization.Coefficient.kappaFacts` proves
[`KappaStatement`](Kappa.md). Let $X$ be a finite free integral character
lattice, let $\theta$ be the pullback of a torus automorphism and put
$d=\theta-1$. Write $K=\operatorname{Hom}(X,\mathbb C^\times)^\theta$ with
the evaluation topology. For the moving lattice $S$ defined below, write
$F=\operatorname{Hom}(S,\mathbb C^\times)^{\theta|_S}$ and let $r:K\to F$
be restriction. Under the hypothesis $d^2x=0\Rightarrow dx=0$, the theorem gives

$$
\pi_0(K)\simeq r(K),\qquad
|\pi_0(K)|\,[F:r(K)]
=\left|\det_{\mathbb R}\big((d|_S)_{\mathbb R}\big)\right|.
$$

The index measures which fixed points on the quotient torus have fixed
lifts. Arthur, *The Endoscopic Classification of Representations* (2013),
§3.2, printed p. 136, identifies the components with the full group of
fixed points on the quotient in the argument for (3.2.5)
(`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
The formula above keeps the index explicit for general lattices. Its
real determinant is on the character space of the quotient torus. Comparison
with the real space attached to a particular reductive group is separate.

## The lattice and the restriction map

Let $q:X\to A$ be the coinvariant projection for the action `twistPowers`.
The quotient map $X\to X/dX$ takes the same value on $\theta x$ and $x$.
Integer induction extends this invariance to all powers, using the relation
at $\theta^{-1}x$ for the inverse step. Hence every generator of $\ker q$
lies in $dX$. The first power supplies the opposite inclusion, proving
`twistPowers_ker`. Taking the inverse image of the torsion in $A$ now gives
`mem_movingLattice_iff`, namely

$$
S=q^{-1}(A_{\mathrm{tors}})=\{x\in X\mid nx\in dX\text{ for some }0\ne n\in\mathbb Z\}.
$$

For $t\in K$ write $\bar t$ for its descent to $A$. Since every torsion
class has a representative in $S$, triviality of $t|_S$ implies triviality
of $\bar t|_{A_{\mathrm{tors}}}$. Conversely, the image of each $s\in S$
is torsion, giving the reverse implication. By
[`componentDuality`](../../Endoscopy/LocalDuality/ComponentsProof.md),
restriction of $\bar t$ to torsion is the image of the component of $t$
under an isomorphism. Thus $\ker r$ is precisely the identity component.
`componentsEquivKappaRange` applies the first isomorphism theorem, sending
the class of each $t$ to $r(t)$ by construction. This step already works
for finitely generated $X$ without semisimplicity.

## The determinant and the splitting condition

For $x\in S\cap\ker d$ choose $nx=dy$ with $n\ne0$. Then $d^2y=ndx=0$,
so semisimplicity at one gives $dy=0$. Torsion-freeness forces $x=0$.
Thus `movingLattice_disjoint_ker` makes $d|_S$ injective, and its integral
determinant is nonzero. The submodule $S$ is finite free over $\mathbb Z$.
Applying [`torusFixedPoints`](TorusFixedProof.md) to `movingTwist` gives
finiteness of $F$ and $|F|=|\det_{\mathbb Z}(d|_S)|$. The isomorphism onto
$r(K)$ gives finiteness of the component group. Substituting its order for
$|r(K)|$ in `Subgroup.card_mul_index` and using `LinearMap.det_baseChange`
to extend the determinant to $\mathbb R$ proves the formula.

If $X=\ker d+S$ integrally, the disjointness just proved gives a direct sum.
Let $p:X\to S$ be projection along $\ker d$. For $x=s+k$ with $s\in S$
and $k\in\ker d$, we have $p(\theta x)=p(\theta s+k)=\theta s=\theta p(x)$.
For any $t\in F$, the character $t\circ p$ is therefore fixed by $\theta$
and hence by every integer power. It restricts to $t$ because $p|_S$ is
the identity. This proves the stated sufficient condition for surjectivity.
