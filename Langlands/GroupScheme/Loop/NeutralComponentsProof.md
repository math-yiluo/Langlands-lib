# From the finite kernel on Picard points to exactness on components

`neutralComponents` proves `NeutralComponentsStatement`. It gives the passage
from (3.9.1) to the component sequence in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.9, p. 50, for smooth affine commutative models with the
presentations specified in the statement.

Let $K$ be algebraically closed. For such a model $J$ over $K[[t]]$, write
$P_J(K)$ for the framed torsor classes with their given geometric topology
and the contracted product defined using `TwistedTorsorStatement`.
By `picardLoop_surjective`, every point is represented by a loop $g$.
Multiplication by that point agrees with translation of frames by $g$,
as `Picard.mul_loop` shows on every representative of a framed torsor.
Translation is continuous by `geometricCosets`. Commutativity gives continuity
in the other variable as well. This proves `picardTranslations` for any
presentation.

Now let $i:H\to G$ be the relative identity component, with $G$ connected
on the generic fibre. Write $S$ for the closed fibre of $G$ and
$C=S(K)/S^0(K)$. The point sequence from `neutralCosets` is

$$
1\longrightarrow C\xrightarrow{\delta}P_H(K)\xrightarrow{p}P_G(K)
\longrightarrow 1.
$$

Here $C$ is finite. To compute $\delta$, use surjectivity of reduction to
lift a component to $G(K[[t]])$, then use the bijection on loops to lift
its generic value to $H(K((t)))$. The resulting loop frames the trivial
$H$-torsor. The homomorphism $p$ extends the structure group along $i$.

The generic fibre of $i$ is an isomorphism by
`IsRelativeIdentityComponent.isIso_field`. On every test algebra,
`extendClass_ofLoop` shows that extension of structure group sends a loop
representative to its image under $i$. Thus `smoothQuotient` applies to
this natural transformation and makes $p$ a quotient map.

Assume that the stages of the presentation of $P_H$ are of finite type.
Then `IndSchemePresentation.geometricComponents` gives openness of the
identity component of $P_H(K)$. With this and the quotient map property,
`componentGroup_spec` gives surjectivity of $\pi_0p$ and identifies its
kernel with the image of $\ker p$ under the component projection $q_H$.
The lemma `componentSequence` replaces this image by that of $q_H\circ\delta$.
Indeed, every element of $\ker p$ has the form $\delta(c)$, and every
$\delta(c)$ belongs to $\ker p$. This proves exactness of

$$
C\xrightarrow{q_H\circ\delta}\pi_0 P_H(K)\xrightarrow{\pi_0p}
\pi_0 P_G(K)\longrightarrow 1.
$$

Injectivity of $\delta$ is part of the point sequence. Exactness here
places no injectivity condition on $q_H\circ\delta$.
