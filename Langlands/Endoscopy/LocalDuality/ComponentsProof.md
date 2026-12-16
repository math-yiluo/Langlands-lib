# Restriction to torsion computes the components of the fixed dual

`Langlands.Endoscopy.LocalDuality.componentDuality` proves
[`ComponentDualityStatement`](Components.md) for an arbitrary group $\Gamma$
acting on a finitely generated abelian group $M$. Write $p:M\to A=M_\Gamma$
for the coinvariant map, $T$ for the torsion subgroup of $A$, and
$D=\operatorname{Hom}(M,\mathbf C^\times)^\Gamma$. Each $\kappa\in D$
descends to a character $\bar\kappa$ of $A$ by `onCoinvariants`.
The homomorphism `torsionRestriction` sends $\kappa$ to $\bar\kappa|_T$.

## Finiteness and extension

The quotient $A$ is finitely generated over $\mathbf Z$, and so is its
submodule $T$ since $\mathbf Z$ is Noetherian. `Module.finite_of_fg_torsion`
applied to `Submodule.torsion_isTorsion` gives finiteness of $T$. Mathlib's
roots of unity instance then gives finiteness of
$\operatorname{Hom}(T,\mathbf C^\times)$.

The quotient $A/T$ is finitely generated and torsion-free over $\mathbf Z$,
hence free and projective. In `torsion_retraction` the projective lifting
property gives a section $s$ of $q:A\to A/T$ by lifting the identity.
Then $r(a)=a-s(q(a))$ belongs to $T$, and $r(t)=t$ for $t\in T$.
Given a character $\chi$ of $T$, `torsionRestriction_surjective` pulls
$\chi\circ r$ back along $p$. This is a fixed character because
$p(\rho(\sigma)x)=p(x)$. Surjectivity of $p$ shows that its descent is
$\chi\circ r$, whose restriction to $T$ is $\chi$.

## The kernel in the coordinate topology

For $t\in T$, choose $y\in M$ with $p(y)=t$. The function
$\kappa\mapsto\bar\kappa(t)$ is evaluation at $y$, which is continuous
by the topology induced by `coordinates`. Its image on the identity
component is preconnected and lies in the finite set of values of all
characters of $T$ at $t$. A finite subset of $\mathbf C^\times$ is
discrete, so this image consists only of the identity character's value $1$.
This proves `connectedComponent_le_ker`.

Conversely, if $\bar\kappa$ kills $T$, it factors through $A/T$.
`exists_additive_log` regards the exponential as a surjective homomorphism
from the additive group of $\mathbf C$ to $\mathbf C^\times$. The complex
logarithm supplies preimages of individual units. Projectivity of $A/T$
then gives an **additive** lift of the factored character. Composing with
$q$ gives $\ell:A\to\mathbf C$ satisfying $\exp(\ell(a))=\bar\kappa(a)$.
Only $A/T$ needs to be free here, so $M$ itself may have torsion.

In `ker_le_connectedComponent` the family

$$
F(z)(x)=\exp\bigl(z\,\ell(p(x))\bigr),\qquad z\in\mathbf C,
$$

consists of fixed characters. Each coordinate is continuous in $z$, as
seen after embedding $\mathbf C^\times$ into $\mathbf C$. Thus $F$ is
continuous into $D$. The complex plane is convex over $\mathbf R$, so the
image is preconnected and contains both $F(0)=1$ and $F(1)=\kappa$.
This puts $\kappa$ in the identity component.

The two inclusions identify the identity component with the kernel of
restriction. `QuotientGroup.quotientKerEquivOfSurjective` now gives the
isomorphism from `Components ρ` to the finite character group of $T$.
On each representative $\kappa$ the isomorphism evaluates by definition
to `torsionRestriction ρ κ`, independently of the section used for extension.
