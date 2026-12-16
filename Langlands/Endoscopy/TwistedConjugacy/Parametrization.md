# Pointed classification of rational classes in a twisted orbit

`Langlands.Endoscopy.TwistedConjugacy.parametrization` proves
[`ParametrizationStatement`](../TwistedConjugacy.md). Fix a `Datum` with
base point $\delta$ and full centralizer $C=Z_G(\delta)$. Write
$p_x=x^{-1}\delta x$ for twisted conjugation. A transporter is an $x\in G$
for which $p_x$ is fixed by $\Gamma$. The equivalence is
\[
  \{p_x:x\in G\}^{\Gamma}/G^{\Gamma}
  \;\simeq\; \ker\bigl(H^1(\Gamma,C)\longrightarrow H^1(\Gamma,G)\bigr),
  \qquad [p_x]\longmapsto [z_x],
  \quad z_x(\sigma)=x\sigma(x)^{-1}.
\]
The kernel is the fibre over the neutral class. The proof uses the
pointwise cocycles and rational conjugacy relation of `TwistedConjugacy`.

## Descent to rational classes

Every rational class has a representative $p$ in the geometric orbit.
Choose $x$ with $p_x=p$. Fixedness of $p$ makes $x$ a transporter, proving
surjectivity of `Datum.rationalClass`. The proof chooses a section of this
surjection and composes it with `Datum.invariant` to define $f$ on classes.
For any transporter $x$, the chosen transporter for $[p_x]$ has endpoint
rationally conjugate to $p_x$ by `Quotient.exact`. Thus
[`transporterChange`](TransporterChange.md) gives $f([p_x])=[z_x]$ for
**every** $x$, independently of the section.

## Recovering a rational conjugator

Suppose $f([p_x])=f([p_y])$. Projecting to $H^1(\Gamma,C)$ and applying
`Quotient.exact` gives a single $a\in C$ such that, for all $\sigma$,
\[
  y\sigma(y)^{-1}=a^{-1}x\sigma(x)^{-1}\sigma(a).
\]
Set $r=x^{-1}ay$. Multiplication on the left by $x^{-1}a$ and on the
right by $\sigma(y)$ gives
\[
  \sigma(r)=\sigma(x)^{-1}\sigma(a)\sigma(y)
   =x^{-1}a\bigl(y\sigma(y)^{-1}\bigr)\sigma(y)=r.
\]
Hence $r\in G^\Gamma$. By `TwistedSpace.conj_mul`, conjugating $p_x$ by
$r$ gives $p_{xr}=p_{ay}=p_y$ since $a$ fixes $\delta$. This proves
injectivity without any commutativity hypothesis on $C$.

## Surjectivity and base point

Represent a kernel element by a $C$-valued cocycle $z$. Its image in
$H^1(\Gamma,G)$ is neutral. The first part of
[`reconstruction`](../TwistedConjugacyReconstruction.md) supplies an $x$
with $z(\sigma)=x\sigma(x)^{-1}$ in $G$. The second part makes $x$ a
transporter and gives $z_x=z$ as cocycles in $C$. The formula for $f$
therefore realizes the given kernel element at $[p_x]$.

`Equiv.ofBijective` turns $f$ into the desired equivalence. For the
identity transporter, $1\sigma(1)^{-1}=1$ at every $\sigma$, so its
cocycle is the unit cocycle. Thus the class of $\delta$ maps to
`Datum.neutralKernel`.
