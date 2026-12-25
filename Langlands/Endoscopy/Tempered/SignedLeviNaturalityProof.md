# Proof of signed Levi naturality

`Langlands.Endoscopy.Tempered.signedLeviNaturality` proves
[`SignedLeviNaturalityStatement`](SignedLeviNaturalityStatement.md) for the
whole family of residual occurrences. It combines three inputs: the scalar
comparison `ScalarAt`, which the statement assumes for every occurrence;
`residualNaturality`, which proves `ResidualNaturalityStatement` in
`Langlands.Endoscopy.Tempered.ResidualNaturalityProof`; and Schur's lemma for
admissible irreducible representations, `admissibleSchur_scalarEndomorphism`.
The argument works on algebraic tensor products. It needs no finiteness of
dimension, so it applies to infinite-dimensional admissible representations.

Notation: $\pi$ is the GL product representation `R.linear.product p`,
$\rho_k$ the full residual model of occurrence $k$ (`packetRep`), $N$ the
connected residual subgroup (`residualGroup`), and
$\tau_k=\pi\boxtimes\rho_k$ the full Levi representation
`R.linear.inducing p (P.toSupport k)`. The scalar
$q_k$ is `B.sign p.residual k z.s₀`, the pairing of $k$ with the residual
component $s$, and $T$ is the signed GL operator `(U.signed z.toWeyl)`.

## Contraction against functionals

`naturalMapLeft` deals with representations $\pi$ of $G$ on $V$ and $\tau$
of $G$ on $W$, endomorphisms $A$ of $V$ and $B$ of $W$, and a linear map
$f\colon V\otimes X\to W\otimes Y$ that is equivariant for the first
factor. If every intertwiner $p\colon\pi\to\tau$ satisfies $pA=Bp$, then
$f(Ax\otimes y)=(B\otimes 1)f(x\otimes y)$. To see this, fix $y$ and a
linear functional $\mu$ on $Y$, and let $c_\mu$ be the contraction
$W\otimes Y\to W$ of the right factor with $\mu$ (`contractRight`). Then
$x\mapsto c_\mu f(x\otimes y)$ is an intertwiner from $\pi$ to $\tau$. Since
$c_\mu$ commutes with $B\otimes1$ (`contractRight_map`), the equation holds
after every contraction. It then holds in $W\otimes Y$ by
`FiniteTensor.eq_zero_of_contractRight`. `swapMap` records how
$1\otimes B$ and $B\otimes1$ correspond under the flip of tensor factors.

## Naturality on a product

`naturalProduct` deals with an admissible irreducible representation $\pi$
of $G$, representations $\rho,\sigma$ of a group $H$, and a subgroup $N$ of
$H$. Let $A$ be any endomorphism of the space of $\pi$, and let $B$ and
$C$ be endomorphisms of the spaces of $\rho$ and $\sigma$. Suppose every
$N$-intertwiner $p\colon\rho|_N\to\sigma|_N$ satisfies $pB=Cp$. Then every
linear map $f$ intertwining $\pi\boxtimes\rho$ and $\pi\boxtimes\sigma$
on $G\times N$ satisfies

$$ f\,(A\otimes B)=(A\otimes C)\,f. $$

For the first factor, Schur's lemma makes every self-intertwiner of $\pi$
a scalar, so it commutes with $A$. Equivariance of $f$ under the
elements $(g,1)$ lets `naturalMapLeft` give
$f(Ax\otimes y)=(A\otimes1)f(x\otimes y)$. For the second factor, conjugate $f$ by
the flips of tensor factors and apply `naturalMapLeft` to
$\rho|_N,\sigma|_N$ with $B,C$. Here equivariance comes from the elements
$(1,h)$ with $h\in N$. This gives $f(x\otimes By)=(1\otimes C)f(x\otimes y)$.
Evaluating on pure tensors and composing the two equations gives the
displayed identity.

## The shifted extension

`shiftExists` composes an extension $A$ for an automorphism $\theta$ with
the operator $\pi(e)$. The inverse operator $\pi(e^{-1})$ makes this a
linear equivalence. The intertwining law of $A$, conjugated by $\pi(e)$,
makes it an extension for $\theta$ followed by conjugation by $e$. Its
underlying linear map is $\pi(e)\circ A$ by construction.

## The main theorem

`signedLeviNaturality` applies `shiftExists` to $\tau_k$, the automorphism
of the lift, $e=(1,\epsilon)$ and the extension `R.extension` at the class
of $s$. The resulting extensions $A_k$ have underlying map `R.shifted`, as
the statement requires. Next it evaluates on pure tensors. The hypothesis
`ScalarAt` for occurrence $k$ writes the extension as $q_k$ times
$T\otimes1$, and $\tau_k(1,\epsilon)$ acts as $1\otimes\rho_k(\epsilon)$.
Hence

$$ A_k = T\otimes\bigl(q_k\,\rho_k(\epsilon)\bigr). $$

Given the hypothesis on equal labels and `ResidualComponent`,
`residualNaturality` shows that every $N$-intertwiner
$p\colon\rho_j|_N\to\rho_k|_N$ satisfies
$p\,(q_j\rho_j(\epsilon))=(q_k\rho_k(\epsilon))\,p$. Applying `naturalProduct` with $A=T$,
$B=q_j\rho_j(\epsilon)$ and $C=q_k\rho_k(\epsilon)$ gives
$fA_j=A_kf$ for every map $f$ intertwining the restrictions of $\tau_j$
and $\tau_k$ to all GL tuples times $N$. This is `NaturalOn` for the full
family.
