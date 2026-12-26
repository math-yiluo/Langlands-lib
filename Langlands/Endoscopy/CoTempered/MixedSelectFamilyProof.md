# Selecting the inducing occurrence by the mixed standard quotient

`mixedSelectFamily` proves `MixedSelectFamilyStatement` by combining the character and Jacquet arguments of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–135, in case (4c) of Lemma 7.2.3.

## The base occurrence

Work in the Jacquet spectrum `I.T.spectrum` of the table. `jacquetCriterion` gives the full derivative criterion there. The signs of the original swapped occurrence `I.swap.occ` give the corrected character on the original blocks (`I.swap.values` together with `I.swap.param`). `mixedTailFamily` supplies the even predecessor rule for this occurrence. `mixedCharacterFamily` then gives vanishing of the first full derivative, a tempered tail `π` of the swapped occurrence, the occurrence `μ` reached from `π` by the ascending derivatives, and two facts about `μ`: its parameter is the base of the replaced blocks, and its generators take the shifted values of those of the swapped occurrence.

By the definition of a tail, `π` belongs to the derivative-stable family `I.base.scope`. The private lemma `scope_ascent` shows by induction on the number of ascending derivatives that `μ` lies in the same family, because the family is closed under derivatives of length at least `2`. The coverage hypothesis `I.fiber` then writes `μ` as `I.E.occ j` for a packet index `j` at the base key `z`.

## The two inducing members

`mixedHead` shows that the standard quotient `I.F.quotient j` has multiplicity one in the packet at `y`. It also gives an occurrence `k'` with this label, whose character pulls back from that of `j` along erasure. `mixedPairing` transfers the multiplicity one to the Aubert correspondent in the packet at `x`. The private lemma `fiber_of_once` turns multiplicity one into a nonempty fiber, and this gives an occurrence `occ` with that label.

The character values follow from the pullback. On the retained generator `e (I.keep b)`, the pullback and `I.old` turn the value into the character of `j` at the generator `e b`. `TableOcc.gen_of_label` identifies this with the generator value of `I.E.occ j` at the block labelled by `b`, since equal labels have equal blocks by `I.E.reads`. The shifted value from `mixedCharacterFamily` then applies. The mixed generator is erased to `0` by `I.drop`, so its character value is `1`.

## The Jacquet words

The quotient occurs among the factors of the last induction by `I.factors`, since it occurs once in its standard module (`I.F.once`). It is not tempered (`I.F.positive`), while every coded occurrence is tempered (`I.tempered`). So it is not the code of any occurrence. `mixedStringFamily` then gives the positive word with the single constituent of multiplicity $(m-1)!$, and also the word computed with the Jacquet operators `I.run.N` after inverse Aubert exchange `I.run.U`. For the negative word, `JacquetHead.preimage` and `c.mark.inducing` identify the starting class with `c.inducingClass`. `I.inverse` and the choice of `occ` identify the end class with the label of `occ`.
