# The simple root ray as a common contracting group

The rank-one direction in Casselman (1980), *The unramified principal series of p-adic groups I*, §1, Remark 1.1, p. 390, is realized here inside the given rational Borel model. The indexed character $a$ is the nonmultipliable positive root. `IsBase` selects $b=a$ in the reduced case and $2b=a$ in the multipliable case.

In `exists_step`, add a sufficiently large multiple of a cocharacter in the simple wall to the indexed coroot. Its pairing with $a$ stays two and all other indexed pairings become positive. Completeness of the positive root list gives the same signs as the original Borel direction, so the resulting generic cocharacter $ν$ still presents the Borel.

For the simple reflection $w$, the only indexed root positive on both $ν$ and $w(-ν)$ is $a$, by the inversion set formula. The common positive roots are therefore exactly the roots in the positive integral multiples of $b$. `common_unipotent` uses intersection of the associated weight semigroup subgroups and equality on weight support to obtain equality of subgroup functors. Evaluation on the field and the model's point identification give `rootPts_map` for the specified Weyl representative. The same signs place negative root points in the opposite unipotent and their conjugates by the inverse representative in the positive one (`negative_mem`).
