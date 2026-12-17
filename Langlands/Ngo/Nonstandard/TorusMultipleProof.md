# Cross multiplication of torus homomorphisms

`Langlands.Ngo.Nonstandard.torusMultiple` proves
[`TorusMultipleStatement`](TorusRealization.md). It compares two choices of
integral multiple in the passage to field tori motivated by Ngô,
*Le lemme fondamental pour les algèbres de Lie*, p. 25, paragraph before
Theorem 1.12.7 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The cross multiplication formula is a consequence of the character
interpretation of the maps.

First, `torusHom_ext` tests equality of field homomorphisms $T\to U$
on all characters of $U$ over a separable closure. Both tori are of
multiplicative type. On this category, the [absolute character
functor](../../GroupScheme/Torus/MultiplicativeTypeAbsoluteEquivalenceProof.md)
is faithful. Its map on a homomorphism $f$ sends $\chi$ to the composite of
$f$ after base change with $\chi$. Pointwise equality of these composites
therefore gives equality of the intertwining maps, then equality of the
morphisms of discrete Galois modules, and finally equality over the field.

Now let $f,g:T\to U$ represent $m\psi^*$ and $n\psi^*$ in the coordinates
$e,d$. Write $i_A,i_B$ for the rationalization maps. Every geometric
character of $U$ is $d(y)$ for some $y\in X_B$. Base change preserves
natural multiples and composition is additive, so $(nf)^*d(y)=n f^*d(y)$.
Thus
$$
 i_A e^{-1}(nf)^*d(y)
   = n m\,\psi^* i_B(y)
   = m n\,\psi^* i_B(y)
   = i_A e^{-1}(mg)^*d(y).
$$
The free lattice $X_A$ embeds in its rationalization by
[`characterRatMap_injective`](DenominatorProof.md). Cancel $i_A$ and
$e^{-1}$ and apply `torusHom_ext` to obtain $nf=mg$. This works for
all natural numbers $m,n$, including zero, without any prime hypothesis.
