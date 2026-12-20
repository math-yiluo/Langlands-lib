# From the maximal reflection tests to the local scalar relation

`Langlands.Endoscopy.CoTempered.localTower` proves
[`LocalTowerStatement`](LocalTower.md). Its first part compares a tower
presentation with a local packet presentation. Its second part deduces
`R.Scalar x` from a criterion for the full flip at the one-block stages,
compatibility, multiplicity-freeness of the ambient packet and the supplied
normalized towers.

## Comparing the two presentations

Fix a model `C` and a tower occurrence $j$. For a residual component $b$,
choose $s$ representing `C.residual b` by surjectivity of `mkQ`. In
`TowerModel.restriction`, `C.upper` and `C.restrict` express the ambient
character on the inclusion of $b$ as the local sign of `C.occ j` on the
padded representative $s$. By `C.lower` and `C.inducing`, the inducing
character at $b$ is the local sign of the first coordinate of `C.occ j`
on $s$. The pairing condition in `R.Realizes p N` equates these signs.

For a word $z$, let $A$ be the tower operator at `C.word z` and $B$ the
local self-intertwiner at $z$. The scalar $c$ in both equations is the
same by `C.upper` and `C.component`. Write $e$ and $f$ for the tower and
local inclusions. The equivalence $T$ from `C.models j` satisfies

$$
T A = B T, \qquad \operatorname{im}(T e)=\operatorname{im}f.
$$

Given $A e(v)=c e(v)$ for all $v$, write $f(w)=T e(v)$ to get
$B f(w)=T A e(v)=c f(w)$. Conversely, write $T e(v)=f(w)$ and use the
local equation to get $T A e(v)=T(c e(v))$. Injectivity of $T$ gives
the tower equation. `TowerModel.acts_iff` applies this linear argument
(`scalar_iff_of_range`) separately to each occurrence. It requires no
choice of an isomorphism between the domains of $e$ and $f$.

## From one reflection to every word

At a `SingleStage`, the model identifies the lengths, so the local
presentation has one block. The assumed implication from the tests gives
`OnSummand` for `flipAll` at every local inclusion. Transporting back gives
the only reflection equation since every index in `Fin 1` equals zero and
`flipAll` maps to the reflection at zero. The permutation elements are
trivial by hypothesis. The residual calculation uses the supplied residual
formula and the restriction just proved. With generation, these facts give
`SingleStage.scalarLIR` by `Presentation.of_generators`.

`Tower.Covered.maximalLIR` follows by induction. The empty tower has no
maximal test. A single stage uses the preceding argument. At each cut apply
it to the outer stage and apply the induction hypothesis to the inner tower.
Together with `GLNormalization` this yields the full tower relation by
[`maximalReduction`](MaximalReductionProof.md).

Finally, for each local presentation, compatibility gives a correspondence
`N` satisfying `Realizes` and hence a splitting `S`. Take the supplied tower
for this splitting. Every local occurrence comes from a tower occurrence
by surjectivity of `C.occ`. Applying `TowerModel.acts_iff` to the image of
each local word now gives the equation on the chosen inclusions. Ambient
multiplicity-freeness allows [`acts_iff_onSummand`](LocalHalvingProof.md)
to extend it to every intertwiner from each marked model, as required by
`R.Acts p N`. The same `N` witnesses the existential quantifier in `R.Scalar x`.

## Source and scope

The reduction follows Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §6.2, Lemma 6.2.1, pp. 104–105, and the one-block
generators and residual extension of §6.3, Lemma 6.3.1(1), p. 106
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The comparison of coordinates is a deduction from `TowerModel`. The theorem
assumes the existence of the covered towers with their normalization and
the sufficiency of the chosen tests for the reflection. Its conclusion is
the scalar relation on summands.
