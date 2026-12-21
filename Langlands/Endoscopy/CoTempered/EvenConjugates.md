# Conjugate flags and the trivial and binary endpoints

These are derived constructions for the parabolic convention of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2 p. 17,
Lemma 7.2.3 p. 125 and Appendix C.1–C.2 pp. 165–168
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

For any `ClassicalParabolics` system, `ComponentSystem.conjugates` takes
all conjugates by elements of the ambient group. For each maximal proper
member $P=gQg^{-1}$, `maximal_frame` proves $Q$ maximal proper in the
original family. Indeed conjugation is an order isomorphism preserving
the whole group, and sends every larger proper member into the new family.
This argument needs only the indicated direction of maximality.

`frame` chooses such a presentation of each maximal proper member.
`moveLevi` conjugates the Levi and radical, transporting their decomposition
and closedness, and uses inverse conjugation followed by the original
product coordinates. For an open index-two comparison subgroup $H$,
$g^{-1}xg\in H$ exactly when $x\in H$, by the multiplication criterion
for the two cosets. Thus the conjugated radical is still in $H$ and
membership of a Levi element in $H$ is still detected in the same residual
subgroup. `onConjugates` assembles the resulting component data. In the
full even orthogonal case `FullSystem.allFlags` and `allSystem` apply this
construction to the standard system on `fullPoints m d`.

If the family contains only the whole group, `endpoints` proves both
`CasselmanNonnegative` and `AubertExponentReflection` for arbitrary smooth
representations, since exponent occurrence requires a maximal proper
member. This applies to any realization of the trivial group, in particular
split $\mathrm O_0$ (`trivialSystem`, `dimension_zero`), without index-two
data. It also applies to the standard and conjugate systems of both binary
forms by `fullP_binary` (`binary`, `binary_all`). In the split binary case
the connected torus already stabilizes both lines, so the full parabolic
convention extends it by the reflection.
