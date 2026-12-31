# Archimedean torus duality by the sign cocycle

`Langlands.Endoscopy.TransferFactor.Arch.torusDuality` proves
[`TorusDualityStatement`](ArchDuality.md) for every characteristic-zero field
$F$ isomorphic to $\mathbb R$ or $\mathbb C$, every separable closure $K/F$
and every $F$-torus $T$. Write $\Gamma=\operatorname{Gal}(K/F)$,
$X=X_*(T_K)$ and $B=(X_\Gamma)_{\mathrm{tors}}$. The pairing uses the
representatives in [`HasSignValue`](ArchFactors.md). The proof adapts the
[tensor calculation for real tori](../../Stabilization/Elliptic/RealTorusPairing.md)
to the given closure and both archimedean fields.

## The degree-two class

The extension $K/F$ is finite by `Rigid.finiteDimensional_of_archimedean`.
The [archimedean Galois group calculation](../Rigid/ArchimedeanGalois.md)
gives $\Gamma=\{1,s\}$ in the real case, with $s$ the conjugation on
$K$, and $\Gamma=\{1\}$ in the complex case. In multiplicative notation
put $a(\sigma,\tau)=-1$ if both arguments are nonidentity and $1$ otherwise.
`exists_sign_class` checks the cocycle identity by cases.

When $|\Gamma|=2$, `sign_nonzero` rules out a coboundary $a=\delta c$.
Evaluation at $(1,1)$ gives $c(1)=1$, so evaluation at $(s,s)$ would give
$c(s)s(c(s))=-1$, contrary to `mul_conj_ne_neg_one`. To see that every
nonzero class equals $[a]$, `nonzero_classes_eq` compares finite group
cohomology with continuous cohomology by `continuousToRelativeEquiv` and
`unitsModuleContinuousEquiv`. The archimedean invariant is injective and
takes all nonzero classes to $1/2$ in $\mathbb Q/\mathbb Z$. In particular
$-[a]=[a]$, so $[a]$ has order two and generates $H^2(\Gamma,K^\times)$.
Together with Hilbert 90, these facts give the Tate class conditions on
all subgroups by [`Rigid.isTateClass_of_card_le_two`](../Rigid/TorusTateNakayama/Archimedean.md).
That lemma also covers the trivial group with the zero class.

## From the tensor cocycle to sign evaluation

The separable closure splits $T$, so $X$ is free of finite rank. Applying
[`finiteTensor`](../LocalDuality/FiniteTensorProof.md) to $[a]$ and then
[`torusSplitting`](../LocalDuality/SplittingProof.md) with splitting field
$K$ gives an isomorphism $b\colon B\simeq H^1(F,T)$. For every lift $x\in X$
of $\xi\in B$, the tensor theorem gives $\sum_\sigma\sigma x=0$ and the cocycle

$$
 z_x(\sigma)=\sum_{\tau\in\Gamma}a(\sigma,\tau)\otimes (\sigma\tau)x
$$

with $K^\times$ written additively in the tensor product. The automorphism
restriction and the point extension in the splitting map are identities
here. At $1$ the sum vanishes. At $s$ only $\tau=s$ contributes, giving
$(-1)\otimes x$ since $s^2=1$. The lemma `sign_eval` identifies its point
with $x(-1)$ by `coefficientEvaluation_tmul_left`, `Splitting.eval_left`
and `Splitting.eval_eq`. Consequently $b(\xi)$ has the required locally
constant representative. For the trivial group the norm condition forces
$x=0$ and the value is one.

Set $d=b^{-1}$. Lifting $d(y)$ now realizes the evaluation of any fixed
character $\kappa$ on $d(y)$ as a sign value for $y$. Conversely, if $x$
occurs in a sign representative, its image $q(x)$ in the coinvariants
satisfies $|\Gamma|q(x)=q(\sum_\sigma\sigma x)=0$. Thus $q(x)\in B$.
The representative constructed for $b(q(x))$ agrees pointwise with the
given one, so $d(y)=q(x)$. This proves both directions of `IsTorusClassMap`.

## Components and functoriality

Write $C_T=\pi_0(\widehat T^\Gamma)$. The theorem
[`componentDuality`](../LocalDuality/ComponentsProof.md) gives finiteness
of $B$ and $C_T$ and an isomorphism $r\colon C_T\simeq\operatorname{Hom}(B,\mathbb C^\times)$
by restriction. The isomorphism $d$ gives finiteness of $H^1(F,T)$.
Every character of $B$ is a restriction by `torsionRestriction_surjective`,
and complex characters separate points of a finite abelian group. Thus sign
evaluation determines $d$ uniquely. The formula $e_T(c)(y)=r(c)(d(y))$
gives `IsTorusDuality`. Every component has a fixed representative, so
this characterization determines $e_T$ uniquely as well.

For $f\colon T\to U$, `hasSignValue_torusH1Map` sends $x$ to $f_*x$ and
postcomposes the point cocycle with $f$. Equivariance preserves the norm
equation, and `cocharacterValue_comp_baseChange` identifies the new value
at conjugation with $(f_*x)(-1)$. The pullback condition on the characters
preserves the scalar. Uniqueness of that scalar on $U$ gives `SignDescentAt`
for arbitrary compatible representatives.

Finally, define $p\colon C_U\to C_T$ by
$p(c)=e_T^{-1}(e_U(c)\circ H^1(f))$. For each fixed character on $U$,
`exists_isDualPullback` gives its pullback on $T$. Sign descent and
injectivity of $e_T$ show that $p$ sends the original component to the
component of this pullback. Uniqueness of the two character isomorphisms
makes the defining identity valid for every admissible pair, and the
identity for one such pair determines $p$ uniquely.
