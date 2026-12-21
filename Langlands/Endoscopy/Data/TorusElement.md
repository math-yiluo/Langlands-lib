# From the matrix element to the point of the dual torus

Langlands–Shelstad, *On the definition of transfer factors*, §3.1 (PDF p. 21),
identify a point $s_T$ of the complex dual torus and use its image modulo
$Z(\widehat G)$ in the pairing with $H^1(F,T_{\rm sc})$. See also §3.4
(PDF p. 25) for the quasi-split factor $\Delta_{III_1}$.

`Langlands.Endoscopy.Data.DualTorusEmbedding D Y` records the matrix
hypotheses for the first step. In the application $Y=X_*(T)$, with the
identification of the matching tori already chosen. The continuous injection
\[
  e:\operatorname{Hom}(Y,\mathbf C^\times)\longrightarrow GL_n(\mathbf C)
\]
has image in the endoscopic dual group $\widehat H$ and its centralizer there
is contained in its image. The membership $s\in\widehat H$ is explicit.
The construction applies to any matrix datum satisfying these conditions.
It does not assert admissibility, algebraicity or the existence of such an
embedding for an arbitrary datum.

By `EndoscopicDatum.commute_s_of_mem_dual`, $s$ commutes with every element
of $\widehat H$. Thus it belongs to the image of $e$. The unique preimage
`e.sT` satisfies `hom_sT`, and `sT_eq_of_conj` shows it is unchanged by
conjugating the embedding in $\widehat H$.

## Restriction and the cocycle

`e.Realizes w b` requires a lift $(g,w)$ in the endoscopic extension acting
on torus points by precomposition with $b:Y\to Y$. Write $c$ for the
actual cocycle `D.cocycle`. The datum equation $sgs^{-1}=c(w)g$ gives
\[
 e(s_T\circ b)=gsg^{-1}=c(w)^{-1}s.
\]
Consequently the unrestricted character is fixed by this action exactly when
$c(w)=1$. But the quotient $(s_T\circ b)s_T^{-1}$ maps into the ambient
centre. On any $y$ satisfying `e.KillsCenter y`, every character mapping
into that centre evaluates to one, so `sT_apply_eq` yields $s_T(by)=s_T(y)$.

For an equivariant lattice map $r:Y'\to Y$ with image satisfying that
condition, `e.fixedRestriction` constructs an element of
`Langlands.Endoscopy.LocalDuality.fixedDual` with underlying character
$s_T\circ r$. The hypotheses specify a dense projection $q:W\to\Gamma$,
lifts realizing the inverse lattice action of $q(w)$, and continuity of
the orbit coordinates after restriction. Applying the calculation to $w^{-1}$
gives invariance at $q(w)$. The equality of continuous coordinates holds on a
closed set containing this dense image and hence everywhere. With the
cocharacter map for $T_{\rm sc}\to T$, these are the conditions needed to
use the restricted point in the pairing. Passage to the component group is
separate from this construction.
