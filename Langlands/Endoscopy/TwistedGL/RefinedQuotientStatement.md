# Radical quotients under refinement of a GL block permutation

`Langlands.Endoscopy.TwistedGL.RefinedQuotientStatement` states the comparison
on the spaces of integration in `NormalizedIntertwining.IsIntertwiningIntegral`.
Take a p-adic field with its canonical topology, a standard block shape $B$
of rank $n$, a subdivision $S_i$ of each block, and any permutation $σ$ of
the blocks. Write $D=B.\mathrm{flatten}(S)$ and let $τ$ move the subdivided
blocks by $σ$, preserving their order within each original block. Write $U_C$
for the upper radical of a shape $C$. For the signed lift $w$ of the
coordinate permutation, put

$$
 U=U_B,\quad V=U_D,\quad U'=w^{-1}U_{σB}w,\quad V'=w^{-1}U_{τD}w.
$$

The two expressions for $w$ agree by `refined_weylRepresentative`. The
statement asks for both inclusions $U\le V$, $U'\le V'$ and a homeomorphism

$$
 (U\cap U')\backslash U' \longrightarrow (V\cap V')\backslash V'
$$

sending the class of **each** $x\in U'$ to its class in the second space.
The same map must carry `inversionMeasure` for $(B,σ)$ to `inversionMeasure`
for $(D,τ)$, for every common σ-finite Borel coordinate measure. These are the
images of product measures under the inversion-coordinate maps. In particular,
when using the self-dual additive Haar measure in the root coordinates, the
comparison requires equality with that scale. The intended reason is that
moving whole blocks introduces no inversions inside a block. The matrix
inversion charts thus use the same set of entries.

## Relation to the twisted integral

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.2 p. 17, §3.3 pp. 67–68, Lemma 3.4.1(1) pp. 69–70 and Theorem 3.4.2,
Step 3 p. 76.

Use $B$ for $\theta(P)$ and $D$ for $\theta(P_1)$. The block permutation
runs from $\theta(M)$ to $M$. Its targets correspond to $P$ and $P_1$.
Conjugating the paper's representatives by $w^{-1}$ gives precisely the
quotient convention above. The measure clause makes explicit the comparison
used when the two integrals are identified in Step 3. This formulation lets
the refinement and permutation vary independently of the representations.
It does not identify the parameter blocks, compare normalizing factors or
assert convergence. This file states the comparison without proving it.
