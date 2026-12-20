# Aubert duality of intertwining operators

`Langlands.Endoscopy.CoTempered.intertwiningAubert` proves [IntertwiningAubertStatement](AubertOperatorStatement.md) for a faithful additive functor $D$ on a full subcategory of smooth complex representations of a group $H$. Given nonzero maps $T$ and $U$ and a common deformation of the transported image $\widehat T$ and $U$, the theorem gives

$$
\widehat T=c\,U \quad\text{for some } c\in\mathbb C^\times.
$$

This is the comparison in Proposition B.3.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 159–160 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The statement takes the functor, the identifications of its values and the deformation as inputs. It applies to one pair of maps at a time. In part (2b) the induced representation decomposes by support. Applying the comparison to each summand allows the two constants to differ.

## Transport and nonvanishing

For $T\colon X\to Y$ and isomorphisms $\iota\colon D(X)\cong X'$ and $\iota'\colon D(Y)\cong Y'$, `dualMap D ι ι' T` is

$$
\widehat T = \iota'\circ D(T)\circ\iota^{-1}.
$$

The lemma `dualMap_comp` proves that transport respects composition by cancelling the intermediate isomorphism with its inverse. The lemma `dualMap_ne_zero` recovers $D(T)=\iota'^{-1}\circ\widehat T\circ\iota$. If $\widehat T=0$, then $D(T)=0=D(0)$ by additivity, so faithfulness gives $T=0$.

## Specializing the two maps

In `Q.FullSubcategory` of `SmoothRep ℂ H`, `smoothHom_ext` reduces equality of morphisms to equality of underlying linear maps. It uses `ObjectProperty.hom_ext`, `SmoothRep.ofHom_hom` and `Representation.IntertwiningMap.ext`. The lemmas `smoothHom_zero`, `smoothHom_smul`, `smoothHom_id` and `smoothHom_comp` compute the underlying linear maps of zero, scalar multiples, identities and composites by definition.

The `Deformation` hypothesis supplies two regular families `first` and `second` specializing at zero to the underlying linear maps of $\widehat T$ and $U$. If `second` vanished there, `smoothHom_ext` and `smoothHom_zero` would give $U=0$. Hence [regularSpecialization](RegularSpecializationProof.md) applies using generic irreducibility of the common source and target families and the at most countable dimension of the source. This step needs only nonvanishing of $U$ at zero, where the paper assumes bijectivity.

Substituting `first_zero` and `second_zero` in the resulting proportionality and applying `smoothHom_smul` and `smoothHom_ext` gives $\widehat T=c\,U$ as morphisms. If $c=0$, this contradicts `dualMap_ne_zero` applied to $T\ne 0$.
