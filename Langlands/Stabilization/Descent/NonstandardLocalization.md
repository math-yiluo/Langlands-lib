# Localization of the rational map of a nonstandard triple

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6 (1)–(3), pp. 697–698, use the rational map $j_*$
over the number field and then at each place. For given triples,
`NonstandardLocalizationStatement` detects compatibility of these
maps by the permutation of signed roots and the positive scale
attached to each root.

Work over a commutative square of fields
\[
\begin{matrix}
F &\longrightarrow& E\\
\downarrow && \downarrow\\
K &\longrightarrow& L.
\end{matrix}
\]
The intended example has $K=F_v$, $E=\overline F$ and
$L=\overline{F_v}$ with an embedding of $E$ over $F$. Each global
group has its pinning over $E$, each local group over $L$.

On each side a `TorusExtension` identifies the group over $K$ with
the scalar extension from $F$, and likewise for its chosen maximal
torus, compatibly with inclusion. It gives a bijection on root
indices preserving the simple roots. The map `push` on cocharacters
uses extension of scalars from $E$ to $L$, the canonical comparison
of the two towers and the torus identification over $K$ extended to
$L$. The split torus over $E$ ensures that `push` is invertible.
Assume `Coroots`, so it carries each integral coroot to the coroot
with the corresponding index.

Write $a,b$ for the identifications on sides one and two, with
subscripts $Y$ for rationalized cocharacters and $I$ for indices.
Then `Localizes`, the equality $b_Y j_*=j_{*,K}a_Y$, holds exactly
when for every signed root $i$ on side two
\[
  a_I(\tau i)=\tau_K(b_I i), \qquad
  b_{\mathrm{scale}}(i)=b_{\mathrm{scale},K}(b_I i).
\]
The triples already include Galois equivariance over the respective
base fields. The criterion assumes the comparison data for the two
tori and does not construct local pinnings.
