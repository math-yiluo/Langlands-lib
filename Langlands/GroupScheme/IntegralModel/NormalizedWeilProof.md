# The finite type Néron property of the normalized fixed Weil model

`Langlands.GroupScheme.IntegralModel.normalizedNeron` proves
[`NormalizedNeronStatement`](NormalizedWeil.md). This is the construction
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.8, Proposition 3.8.2, printed p. 49, in a setting where
the comparison on the original cover is given. The mapping property and
the computation on field points refer to the opening paragraph of §3.8
and the proof of Lemma 3.8.1 on p. 48
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

Let $k$ be algebraically closed, $R=k[[t]]$ and $F=k((t))$. For a cover
algebra $D$ with a $W$-action and a finite free lattice $X$ with a
$W$-action, write
$$
P_D(A)=\operatorname{Hom}_W(X,(D\otimes_R A)^\times)
$$
for the equivariant characters. We start with a finite free $R$-algebra
$C$ whose generic fibre is étale and an affine commutative group scheme
$G/R$ with a comparison $j:G(-)\to P_C$ invertible on $F$-algebras.
The generic group $T=G_F$ is affine by base change.

## The model and its generic identification

Let $B$ be the integral closure of $R$ in $F\otimes_R C$.
`NormalizedCover.normalization` gives finite freeness of $B$ and the
bijectivity of $F\otimes_R B\to F\otimes_R C$. Consequently
`etale_normalization` gives étaleness of $F\otimes_R B$ over $F$, and
`integralClosure_tensor` identifies $B$ with the integral closure of
$R$ in $B\otimes_R F$.

The finite group $W$ acts on $B$ by restriction from the generic algebra.
Its order is a unit in $k$, hence also in $R$ by the constant series map.
`FixedWeil.representation` therefore supplies a smooth affine commutative
group scheme $H/R$ and an isomorphism $d:H(-)\simeq P_B$. The model
$M$ is exactly `normalizedModel` for these data. Its group is $H$ and its
generic identification $m:H_F\simeq T$ inverts the generic fibre of
$$
G(-)\xrightarrow{j} P_C \longrightarrow P_B \xrightarrow{d^{-1}} H(-),
$$
where the middle map is induced by $C\to B$. This middle map becomes an
isomorphism on $F$-algebras because the base change of $C\to B$ is
inverse to the normalization comparison.

## Integral points and extension

We apply [`fixedWeilBounded`](FixedWeilBoundedProof.md) to $T$, $M$ and
$d$. This uses $m^{-1}$ to read a point of $T(F)$ as an equivariant
character. The resulting greatest bounded subgroup is the image of
$H(R)$ in $T(F)$ under the model's own integral point map. The same
image is the kernel of a surjection $T(F)\to\mathbb Z^n$ for some $n$,
obtained by taking coordinates on the image of the component valuations.

Smoothness of $H$ gives smoothness of $M$ directly. Applying
[`finiteTypeNeronOfBounded`](FiniteTypeNeronProof.md) with the greatest
bounded subgroup just obtained proves injectivity of the integral point
map and the finite type Néron property. Explicitly, for every smooth
quasi-compact group scheme $L/R$ and isomorphism $e:L_F\simeq T$, there
is a unique homomorphism $f:L\to H$ with $m\circ f_F=e$.
