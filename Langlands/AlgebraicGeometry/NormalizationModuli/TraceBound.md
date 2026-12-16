# Discriminant bounds and numerator ideals

The namespace is `Langlands.AlgebraicGeometry.NormalizationModuli`.
This is an algebraic step in the trace construction suggested in
`Langlands.AlgebraicGeometry.NormalizationModuli`. Its purpose is to
encode a finite enlargement by an ideal containing the discriminant.
All results here are derived from linear algebra and ideal arithmetic.

## Bounding the enlargement

Let $f:B\to C$ be an injective homomorphism of commutative $R$-algebras,
with $B$ finite free with basis $e$ and $C$ finite projective over $R$.
Put $J=\{r\in R:rC\subseteq f(B)\}$. Suppose that if $rx=ry$ for all
$r\in J$, then $x=y$ in $C$. This is the separation hypothesis `hsep`.
For instance, it suffices that $J$ contain one element acting injectively
on $C$. There is no reducedness hypothesis on $R$.

`discr_smul_mem_range` gives $\operatorname{disc}(e) C\subseteq f(B)$.
`discr_mul_mem_range` writes this with multiplication by $f(d)$ where
$d$ is the image of the discriminant in $B$.

* `exists_trace_on_overalgebra` splits a finite free surjection
  $p:R^n\to C$ by $i$ and defines the linear form $\tau(c)$ as the
  trace of $i\circ m_c\circ p$, where $m_c$ is multiplication by $c$.
  If $f(b)C\subseteq f(B)$, multiplication by $f(b)$ factors as
  $f\circ g$ with $g:C\to B$. Cyclicity of trace for the two maps
  $i\circ f$ and $g\circ p$ gives $\tau(f(b))=\operatorname{Tr}_B(b)$,
  since $g\circ f=m_b$. This step does not use `hsep`.
* For $z\in C$ take $v_j=\tau(z f(e_j))$ and let $M$ be the trace
  matrix of $e$. For each $r\in J$, write $rz=f(b)$. Applying the
  trace identity to $b e_j$ gives $rv=M[b]_e$. Set $w\in B$ to have
  coordinate vector $\operatorname{adj}(M)v$, using `Matrix.cramer`.
  The adjugate identity yields $rw=\det(M)b$, so
  $r f(w)=r\operatorname{disc}(e)z$. Applying `hsep` proves the claim.

## Ideals and morphisms

For any ring homomorphism $f:B\to C$ and $d\in B$, `numeratorIdeal f d`
is $I_f=f^{-1}(f(d)C)$. It contains $d$. If $f$ is injective and
$f(d)C\subseteq f(B)$, `numeratorIdeal_sq` gives $I_f^2=dI_f$.
Indeed, for two numerators with images $f(d)x$ and $f(d)y$, their
product is $d$ times the numerator of $xy$. The reverse inclusion
uses $d\in I_f$.

Under these same two hypotheses on $f$, let $g:B\to D$ be a ring map
such that $g(d)$ acts injectively on $D$. `existsUnique_lift_iff`
identifies the existence of a unique ring map $C\to D$ over $B$ with
$I_f\subseteq I_g$. A map sends a witness of divisibility to a witness.
Conversely, choose $b(x)\in B$ with $f(b(x))=f(d)x$ for every $x\in C$.
The inclusion gives $\varphi(x)$ with $g(d)\varphi(x)=g(b(x))$.
Injectivity of $f$ gives additivity of $b$ and $d b(xy)=b(x)b(y)$.
Cancelling $g(d)$ in the corresponding equations proves that $\varphi$
is a ring map over $B$ and is unique. These results concern algebras on
an affine chart. The hypotheses on them must be justified separately
when applying them to families of curves.
