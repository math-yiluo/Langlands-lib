# Effective descent of a matrix cocycle

`Langlands.GroupScheme.GLFrame.cocycleDescent` proves
`CocycleDescentStatement` from `Langlands.GroupScheme.GLFrame.Cocycle`.
For a faithfully flat commutative algebra $A$ over $R$ and a rank $r$
cocycle $C$, it constructs a finite projective $R$-module of constant
stalk rank $r$ and frames realizing $C$ on all affine tests of the cover.
The proof is an internal equalizer argument using the cocycle laws and
faithfully flat descent of module properties.

## The compatible vectors

Write $x(v)$ for application of an algebra map $x$ to each entry of a
column $v$. Let $i,j$ be the two inclusions into $A\otimes_R A$. The map
`diff` is the $R$-linear map

$$
d\colon A^r\longrightarrow (A\otimes_R A)^r,\qquad
v\longmapsto j(v)-C(i,j)i(v).
$$

Take $K=\ker d$. For any two maps $x,y\colon A\to S$, the map from the
tensor product to $S$ determined by the pair takes $d(v)$ to
$y(v)-C(x,y)x(v)$ by naturality of $C$. In particular every $v\in K$
satisfies $y(v)=C(x,y)x(v)$ (`compatible`).

## The isomorphism on the cover

Flatness makes $A\otimes_R K\to A\otimes_R A^r$ injective with image
$\ker(1\otimes d)$. For $w\in A\otimes_R A^r$, write $w(x,y)$ for the
vector obtained by evaluating the two factors at $x$ and $y$. On pure
tensors this gives $x(a)y(v)$ for $a\otimes v$. Evaluation at the
universal pair $i,j$ is the equivalence `TensorProduct.piRight` between
$A\otimes_R A^r$ and $(A\otimes_R A)^r$.

For a triple $x,y,z\colon A\to S$, `ev_diff` computes the evaluation of
$(1\otimes d)w$ at this triple as

$$
w(x,z)-C(y,z)w(x,y).
$$

The diagonal map sends $w$ to $w(\mathrm{id},\mathrm{id})$. On the
kernel it is injective. Indeed, if the diagonal vanishes then $w(i,i)=0$,
and evaluation at $(i,i,j)$ gives $w(i,j)=0$. For surjectivity,
`sectionOf` assigns to $v\in A^r$ the tensor whose value at $(i,j)$ is
$C(i,j)i(v)$. Naturality gives its value $C(x,y)x(v)$ at any pair.
The displayed difference vanishes on the universal triple in
$A\otimes_R(A\otimes_R A)$ by $C(y,z)C(x,y)=C(x,z)$, so the tensor
lies in the kernel. Its diagonal is $v$ since the cocycle identity and
cancellation give $C(x,x)=1$.

On $A\otimes_R K$ the diagonal is the $A$-linear extension of the
inclusion of $K$ into $A^r$. Thus `cover_bijective` gives an isomorphism
$e\colon A\otimes_R K\simeq A^r$ taking $1\otimes v$ to $v$.

## Projectivity, rank and frames

`projectiveOf` descends finite presentation by
`Langlands.CommutativeAlgebra.finitePresentation_of_finitePresentation_tensorProduct`
and flatness by `Module.Flat.of_flat_tensorProduct`. A finitely presented
flat module is finite projective. Every prime of $R$ lifts to a prime of
$A$ by faithful flatness. At a lift, `Module.rankAtStalk_baseChange` and
$e$ identify the desired rank with that of $A^r$. Nontriviality of $A$
for this calculation follows from the lifted prime. The argument allows
the zero ring and $r=0$.

The frame over $A$ is $e^{-1}$. For each $x\colon A\to S$, `solutionOf`
restricts this frame along $x$. A frame $b$ is determined by the columns
$b^{-1}(1\otimes v)$ for $v\in K$ since these tensors generate the
extended module. The comparison for successive scalar extensions sends
$1\otimes v$ to $1\otimes(1\otimes v)$, so restriction applies the given
ring map entrywise to these columns (`coord_restrict`). Thus the frame
$b(x)$ has columns $b(x)^{-1}(1\otimes v)=x(v)$, functorially in $S$.
The action `act` precomposes a frame with the inverse matrix, so it
multiplies these columns by the matrix itself. The equality
$y(v)=C(x,y)x(v)$ now gives precisely $b(y)=b(x)\circ C(x,y)^{-1}$.
