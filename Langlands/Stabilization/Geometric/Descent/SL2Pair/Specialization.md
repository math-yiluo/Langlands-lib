# Geometric descent at a quarter turn paired with a shear

`SpecializationStatement` gives an example for Arthur, *A stable trace
formula II. Global descent formulas*, §1, pp. 11–14, especially (1.4),
and §2, p. 25, (2.8). Over $\mathbb Q$ take $G=SL_2\times SL_2$ with
trivial central data and put

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
u=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
c=(J,1),\qquad \gamma=(J,u).
$$

Here $u$ denotes the displayed upper transvection. The connected
centralizer model is $H=\mathrm{Res}^1_{\mathbb Q(i)/\mathbb Q}
\mathbb G_m\times SL_2$ with the norm-one torus embedded by the matrices
commuting with $J$. The model shear is $(1,u)$. Take any finite set $S$
containing the infinite place and all places over $2$.

## Hypotheses

The algebraic inputs are [Jordan decomposition](Jordan.md), the
[centralizer calculation](Centralizer.md), [the discriminant](Discriminant.md),
[Hilbert 90](Frame.md), the [restricted product](Global.md), and the
[descendant level theorem](../DescendantLevels.md). The split levels are
those from the product integral model. Choose geometric test spaces,
distribution bases $D,E$ and coefficient families $C,A$ on $G,H$
respectively. Use the model action compatible with the unipotent basis,
ordinary germ transport and the [two orbital lift measures](OrbitalRatios.md).
Require [normalization on matching tests](ModelGerms.md) at their ratio,
using the regular integral convention of Arthur, *A stable trace formula I*,
§1, (1.4) and (1.6). These are explicit analytic hypotheses.

## Geometry and labels

The assertion includes nonsemisimplicity of $\gamma$, noncentrality and
ellipticity of $c$, nontrivial unipotence of the shear, representation of
the point centralizer by the indicated model and hyperspecial levels
outside $S$ for the pair and its descendant. The localized product of $c$
and the image of the model shear equals the localization of $\gamma$.

Let $e$ be the orbital label of $\gamma$ and $\alpha$ that of the model
shear. Both invariant forms are nonzero. The label $e$ is admissible,
elliptic, extended elliptic and outside the unipotent part. The admissible
label $\alpha$ is elliptic unipotent and extended elliptic unipotent.
The model is strictly smaller in derived dimension. Among the full
unipotent basis on the model component, [matching the ambient
coordinate](ModelMatching.md) singles out exactly the shear label.

## The two sums

On the rational fibre $I$ above the semisimple class of $e$, use the
[representatives](RotationFibre.md) $x_d$ with $x_{d_0}=c$. Write

$$R(b)=\sum_{d\in I} i(x_d)b(d).$$

Let $a$ be any matching label. Suppose that $b(d_0)$ and $b_E(d_0)$ are
[normalized rational orbit sums](../RationalOrbitSum.md) at $a$ of
$A.aEll$ and $A.aEndEll$ respectively. This includes the reciprocal
rational component order. Values at all other indices are arbitrary.
The statement asserts

$$R(b)=A.aEll(\alpha),\qquad R(b_E)=A.aEndEll(\alpha).$$

It also gives the specialization of each ambient identity separately.
If $C.aEll(e)=R(b)$, then $C.aEll(e)=A.aEll(\alpha)$. If
$C.aEndEll(e)=R(b_E)$, then $C.aEndEll(e)=A.aEndEll(\alpha)$.
For any family containing the [model case](ModelInduction.md), the
induction hypothesis for $G$ on that family gives $R(b_E)=R(b)$.
Together with both ambient identities this gives $C.aEndEll(e)=C.aEll(e)$.
The calculations of the right sides do not depend on those two identities.
