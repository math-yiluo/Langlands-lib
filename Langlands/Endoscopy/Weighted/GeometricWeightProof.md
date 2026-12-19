# Rational classes, torus cohomology and the toral class weights

`Langlands.Endoscopy.Weighted.GeometricLie.weight` proves
`WeightStatement` from [GeometricWeight](GeometricWeight.md), with the same
binders: a nonarchimedean local field $F$ with separable closure $K$, an
affine group scheme $M$ locally of finite type over $F$, a rational Lie
vector $x$ of $M$, and a morphism $j:T\to M$ from a commutative group scheme
representing the full Lie-element centralizer of $x$.

## Notation

Write $\Gamma=\operatorname{Aut}_F(K)$, $G=M(K)$ (`Points K M`) acting on the
tangent kernel by the adjoint action, and $\bar x$ (`extend K M x`) for the
Galois-fixed base point. Let $e:\operatorname{Stab}_G(\bar x)\xrightarrow{\sim}T(K)$
be `centralizerEquiv`; it is $\Gamma$-equivariant by `centralizerEquiv_smul`.
For a transporter $g$ (an element with $g\bar x$ Galois-fixed),
`StableOrbit.invariant` is the class $\operatorname{inv}(g)$ of the cocycle
$\sigma\mapsto g^{-1}\sigma(g)$ in the locally constant first cohomology of
$\operatorname{Stab}_G(\bar x)$. By definition,
$\operatorname{classInvariant}(A,c)=e_*\operatorname{inv}(A(c))$ for a choice
$A$ of transporters (`LieClassPoints`) and a rational class $c$. The local
constancy of $\sigma\mapsto\sigma(g)$ on $G$ is
`GaloisPoint.conjugate_isLocallyConstant`, which uses that $K/F$ is
algebraic and $M$ is affine and locally of finite type.

## Transporter invariants detect rational classes

`StableOrbit.parametrization` gives a bijection $p$ from the rational classes
to the locally constant classes of $\operatorname{Stab}_G(\bar x)$ that become
neutral in the cohomology of $G$ (`StableOrbit.Kernel`), such that the underlying
class of $p(\operatorname{rationalClass}(g))$ is the class of the transporter
cocycle of $g$, that is, the class underlying $\operatorname{inv}(g)$. Hence
for transporters $g,g'$,

$$
\operatorname{inv}(g)=\operatorname{inv}(g')\iff
\operatorname{rationalClass}(g)=\operatorname{rationalClass}(g').
$$

If the invariants agree, the two values of $p$ have equal underlying
classes, so they are equal (two subtype extensionalities) and injectivity of
$p$ gives the equality of rational classes. Conversely, equal rational
classes have equal images under $p$, hence equal underlying classes, and the
invariants are equal by subtype extensionality.

## Inverting the change of coefficients

Two auxiliary lemmas of the file are private. `symm_smul` states that the
inverse of an equivariant isomorphism is equivariant: apply $e$ to both sides
and use equivariance of $e$. `mapContinuousH1_symm` states that changing
coefficients along $e$ and then along $e^{-1}$ (`mapContinuousH1`) is the
identity on locally constant classes; on a cocycle representative $z$ this is
$e^{-1}(e(z(\sigma)))=z(\sigma)$ for every $\sigma$. Applied to
$\operatorname{classInvariant}(C,c)$ it returns $\operatorname{inv}(C(c))$.

## The first clause

Let $A,B$ be choices of transporters and $c,c'$ rational classes. If
$\operatorname{classInvariant}(A,c)=\operatorname{classInvariant}(B,c')$,
apply $e^{-1}_*$ to obtain $\operatorname{inv}(A(c))=\operatorname{inv}(B(c'))$.
The previous section gives
$\operatorname{rationalClass}(A(c))=\operatorname{rationalClass}(B(c'))$, which
is $c=c'$ by the field `class_repr` of $A$ and of $B$. Conversely, for $c=c'$
both $A(c)$ and $B(c)$ have rational class $c$, so their invariants agree and
so do their images under $e_*$.

## The second clause

Assume `TorusDualityAt F K T`. The proof uses two of its conjuncts: finiteness
of `TorusH1 F K T` and the existence of an isomorphism $d$ with
`IsTorusClassMap F K T d`; the finiteness of the components and the two
uniqueness assertions are not needed.

- Finiteness. For the choice `representatives K M x`, the map
  $c\mapsto\operatorname{classInvariant}(\text{representatives},c)$ into the
  finite group `TorusH1 F K T` is injective by the first clause, so the
  rational classes are finite (`Finite.of_injective`).
- Weights. Take the $d$ just obtained. For choices $A,B$, a fixed dual element
  $\kappa$, a rational class $c$ and $v\in\mathbb C^\times$, `classWeight_eq`
  rewrites the weight as the image in $\mathbb C$ of
  $\kappa(d(\operatorname{classInvariant}(A,c)))$, where $\kappa$ acts through
  `torsionRestriction`. The first clause with $c'=c$ replaces $A$ by $B$
  inside. `IsTorusClassMap` at $\kappa$, $\operatorname{classInvariant}(B,c)$
  and $v$ turns `HasTorusValue` into the equation
  $\kappa(d(\operatorname{classInvariant}(B,c)))=v$ in $\mathbb C^\times$, and
  injectivity of $\mathbb C^\times\to\mathbb C$ (`Units.val_inj`) identifies
  the two equations.

No torus hypothesis on $T$ is used beyond `TorusDualityAt`, and the first
clause holds without any duality assumption.
