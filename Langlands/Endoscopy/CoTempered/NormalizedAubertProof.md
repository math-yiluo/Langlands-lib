# Aubert duality of normalized intertwining operators (Corollary B.3.3)

`Langlands.Endoscopy.CoTempered.normalizedAubert` proves `NormalizedAubertStatement` of [the Aubert operator statements](AubertOperatorStatement.md). This is Corollary B.3.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed p. 161. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

The theorem compares the operators on one representation at a time. In case (2) of the corollary the argument applies separately to each of the two support summands, so the constants may differ. The functors, identifications, deformation and description of the transported extension as an induced map are hypotheses.

Write $\widehat{f}$ for `dualMap D ι ι' f`, using the source and target identifications among $\iota_X$, $\iota_Y$ and $\iota_Z$. The composite $T\gg E$ applies $T$ first and then $E$.

1. `intertwiningAubert` from the module `Langlands.Endoscopy.CoTempered.IntertwiningAubertProof` applies to $T$ and $U$ with the given deformation. It gives $c_0\ne0$ with $\widehat{T}=c_0\,U$.
2. Both $E'$ and $e$ map $\tau_w$ to $\tau$, so $E'^{-1}\gg e$ is an endomorphism of $\tau$. Since $\tau$ is irreducible of at most countable dimension, `Langlands.countableDimensionalSchur` makes the underlying intertwining map scalar. The lemmas `smoothHom_ext`, `smoothHom_smul` and `smoothHom_id` lift this equality to $E'^{-1}\gg e=d\cdot\mathrm{id}_\tau$. Precomposing with $E'$ gives $e=d\,E'$.
3. If $d=0$, then $e=0$, so $\widehat{E}=I(e)=I(0)=0$. This contradicts `dualMap_ne_zero`, because $E\ne0$ and $D$ is additive and faithful. Hence $d\ne0$.
4. `dualMap_comp` splits the transported composite. Substitute the two scalar identities and $\widehat{E}=I(e)$. The functor $I$ preserves scalar multiples by `Functor.map_smul`, and composition is bilinear by `Linear.smul_comp` and `Linear.comp_smul`. Thus

$$
\widehat{T\gg E}=\widehat{T}\gg\widehat{E}=(c_0\,U)\gg I(d\,E')=(c_0d)\,\bigl(U\gg I(E')\bigr).
$$

The constant $c_0d$ is nonzero.
