# Reconstructing a rational point of a twisted orbit

`Langlands.Endoscopy.TwistedConjugacy.reconstruction` proves
`ReconstructionStatement` directly from the [twisted conjugacy definitions](TwistedConjugacy.md).
Let $\delta$ be the fixed base point, $C$ its full centralizer in $G$, and
$z$ a $C$-valued cocycle. Write $z_\sigma$ also for its value in $G$.

## Neutrality in the ambient group

The map `includeH1` sends $[z]$ to the class of `includeCocycle z`.
By `Quotient.eq`, this class equals `neutral` precisely when some $x\in G$
relates the included cocycle to the unit cocycle in `cohomologySetoid`.
For this same $x$ and each $\sigma\in\Gamma$, the defining equation is
\[
  1=x^{-1}z_\sigma\sigma(x)
  \quad\Longleftrightarrow\quad x=z_\sigma\sigma(x)
  \quad\Longleftrightarrow\quad z_\sigma=x\sigma(x)^{-1}.
\]
These reversible multiplications give both directions of the equivalence.

## Recovering the cocycle

Take any $x$ satisfying the last equation for all $\sigma$. Write
$p_y=y^{-1}\delta y$ for twisted conjugation. Equivariance (`Datum.smul_conj`)
and the right action law (`TwistedSpace.conj_mul`) give
\[
  \sigma(p_x)=p_{\sigma(x)}=p_{z_\sigma\sigma(x)}=p_x.
\]
Indeed, conjugating first by $z_\sigma\in C$ fixes $\delta$, and
$z_\sigma\sigma(x)=x$. Thus $x$ is a transporter with a rational endpoint.
Its `transporterCocycle` has value $x\sigma(x)^{-1}=z_\sigma$ in $G$.
Subtype extensionality gives equality in $C$, and function and subtype
extensionality then give equality of the cocycles themselves.
