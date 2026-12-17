# Beauville–Laszlo patching by compatible dual bases

`Langlands.CommutativeAlgebra.BeauvilleLaszlo.vectorBundlePatching` proves
`VectorBundlePatchingStatement` from [VectorBundle](VectorBundle.md). For a
commutative ring $A$ and a regular element $f$, write $B=A[1/f]$,
$C=\widehat A$ for the ordinary $(f)$-adic completion and $D=C[1/f]$.
The functor `restrictBundles` is fully faithful and essentially surjective.
The proof works over arbitrary $A$ and requires no flatness of $C$ over $A$.

The argument constructs finite dual bases on the two pieces that agree on
$D$. Here a dual basis of a module $X$ means a finite family of vectors
$x_t$ and linear forms $l_t$ with $\sum_t l_t(z)x_t=z$ for every $z$.
Such a family encodes a splitting of a finite free module onto $X$.
`dualBasis` obtains one from Mathlib's
`Module.Finite.exists_comp_eq_id_of_projective`, and `finite_of_dual`
constructs the splitting in the other direction. The auxiliary notions
`Square`, `Match`, `Dual` and `Frame` in the namespace `Patching` organize
this argument.

## Scalars

Write $i,j,p,q$ for the maps $A\to B$, $A\to C$, $B\to D$, $C\to D$ and
write $f$ also for its images. `approx` lifts the residue of $c\in C$ at
level $n$ to an $a\in A$. The kernel computation
`AdicCompletion.pow_smul_top_eq_ker_eval` gives $c-j(a)\in f^n C$.
Conversely, `reflect` evaluates at level $n$ to deduce $a\in f^n A$ from
$j(a)\in f^n C$. If $fc=0$, the approximation gives $fa\in f^{n+1}A$.
Cancellation gives $a\in f^n A$, so $c$ has zero residue at every level.
Thus $f$ is regular in $C$ (`regular`).

Both localization maps $i,q$ are now injective. For $p(b)=q(c)$, write
$f^n b=i(a)$. Injectivity of $q$ gives $j(a)=f^n c$, so $a=f^n a'$ by
`reflect`. Then $i(a')=b$ and $j(a')=c$, and injectivity of $i$ gives
uniqueness. `canonical` packages this pullback property with approximation,
invertibility in $B$, commutativity and clearing denominators in $D$.

## Constructing compatible dual bases

Let $X,Y$ be finite projectives over $B,C$ respectively and let
$e:D\otimes_B X\simeq D\otimes_C Y$ be the comparison. The condition
`Match` on $x,y$ is $e(1\otimes x)=1\otimes y$. The condition `Dual` on
$l,m$ says that the extended forms satisfy $l_D=m_D\circ e$. Their
values on matching vectors then give compatible scalars. A `Frame` is a
finite family of such vector and form pairs with prescribed scalar
multiplications as the two sums of rank-one maps.

1. **Clearing denominators.** Start with a dual basis on $X$. In a dual
   basis of $Y$, take the coordinates of the transported vectors and the
   values of the transported forms on the generators. `common` clears all
   these elements of $D$ by one power $f^k$. The dual basis expansions
   give matching vectors and forms over $C$ for the scaled family over $B$
   (`clearBoth`). The sum on $X$ is now $f^{2k}\operatorname{id}$. The
   same identity holds on $Y$ after transport over $D$, hence already over
   $C$ by `tensor_inj`, which tests equality by dual coordinates and the
   injection $q$. Write $r=f^{2k}$ and denote the resulting family by
   $(x_t,y_t,l_t,m_t)$ (`scaledFrame`).
2. **Approximation.** If $rz=\sum c_t a_t$ over $C$, choose $u_t\in A$
   with $c_t-j(u_t)=r^2 v_t$. Then
   $$\sum j(u_t)a_t=r\left(z-r\sum v_t a_t\right).$$
   Apply `coefficients` first to $rz=\sum m_t(z)y_t$ and then to the dual
   identity $r\lambda=\sum\lambda(y_t)m_t$. On the open piece divide the
   corresponding combinations by $r$, which is a unit there. Cancelling
   $r$ on the overlap proves that every vector and every form on $Y$ can
   be approximated modulo $r$ by a matching pair (`approxVec`, `approxDual`).
3. **Correction.** Approximate a dual basis of $Y$ this way. On each piece
   let $E$ be the identity minus the sum of the new rank-one maps. These
   two errors preserve matching pairs (`match_err`). On $Y$ the error has
   values in $rY$ by expansion of the differences (`err_dvd`). Choose
   $rw_t=E_X(x_t)$ and $rw'_t=E_Y(y_t)$. The first equation uses the unit
   in $B$, and the second uses the divisibility just proved. The new
   vectors match because $r$ is invertible in $D$. Now
   $$r\sum_t l_t(z)w_t=E_X\left(\sum_t l_t(z)x_t\right)=rE_X(z),$$
   and the same holds on $Y$ with $m_t,w'_t$. Multiplication by $r$ on
   $Y$ is injective since $Y$ embeds into its localization. Thus adjoining
   these terms corrects the error exactly (`correct`, `compatibleBasis`).

## Objects and morphisms

`Square.matchingPairs` applies to any $A$-module $P$ equipped with
$A$-linear maps to the finite projective modules $X,Y$ that identify
its elements bijectively with matching pairs. Lift the compatible dual
basis vectors to $P$. Their forms give, by the scalar pullback
property, $A$-linear forms on $P$ (`descendLinear`). The dual basis identity
holds in both coordinates, proving $P$ finite projective. The two
projections induce isomorphisms $B\otimes_A P\simeq X$ and
$C\otimes_A P\simeq Y$. In `proj_bijective` the inverse sends a vector to
the combination of $1\otimes z_t$ with its local dual coordinates, where
$z_t$ are the matching generators. The two dual basis identities verify
the composites, checking the tensor side on $1\otimes z$.
In `effective` the module $P$ is the submodule of matching pairs in
$X\times Y$, with its coordinate projections.

Conversely, take a finite projective $A$-module $N$ and a comparison
between its two scalar extensions over $D$ that matches the images of
every $z\in N$. In `Square.uniqueMatch`, evaluate the extended forms from
a dual basis of $N$ on any matching pair. `dual_form` makes the values
compatible, so the scalar pullback lifts them to $A$. Summing the basis
vectors with these coefficients gives the desired element of $N$.
Injectivity of the map to $B\otimes_A N$ gives uniqueness. Both results
use the hypotheses of `Square` and apply beyond the completion case.

`overlap_gen` uses `ModuleCat.extendScalarsComp_hom_app_one_tmul` on both
sides and computes transport across the equality of ring maps. It shows
that `overlapIso` takes $1\otimes(1\otimes z)$ to the corresponding tensor
on the other side. These generators determine maps by `nested_ext`.
Consequently the two projection isomorphisms respect the specified
comparison and give an isomorphism of comma objects (`essSurj`).

For a compatible pair of maps between restrictions, evaluate the maps on
$1\otimes z$ and take coordinates in a dual basis of the target. The
extended coordinate forms agree on the overlap by `dual_form`.
`descendMap` applies `descendLinear` to each coordinate and recombines them
using the target vectors. Extension gives both original maps (`full`).
Uniqueness already follows on the open piece by `tensor_inj` for $i$
(`faithful`). These three properties give the claimed `IsEquivalence`.

## Source and scope

The statement is the finite projective case of Beauville and Laszlo,
*Un lemme de descente*, `beauville-laszlo-1995-descente`, author copy
pp. 1–3, abridged theorem and Remark 1, SHA-256
`379f4b142b0b00330bbed76a2481ca3baf07403706e40bb37d3b3c24198bf4e8`.
The matching pairs are the kernel in their argument, with the completed
component made explicit using its injection into the localization. The
proof here derives effectiveness directly by the dual basis construction.
It treats the classical square in the finite projective case of Bouthier
and Česnavičius, *Torsors on loop groups and the Hitchin fibration*,
`bouthier-cesnavicius-2022-loop-torsors`, arXiv copy p. 21, Lemma 2.2.11(a),
SHA-256 `ec4b02a2b0821c28646c94699fa4b7eae24c5a07ed48ed1baecf1004934564b7`.
The more general module and torsor assertions lie outside this proof.
