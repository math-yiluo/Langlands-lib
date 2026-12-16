# Adjoint action and dilation on the affine Lie scheme

For an affine group scheme $G$ over $\operatorname{Spec}R$,
`VectorActions G` packages two left scheme actions on `vectorScheme G`.
The action of $G$ must act on every affine test algebra $A$ as
`GroupScheme.adjoint G A`, conjugation of a dual-number kernel element by
a constant lift. The action of $\mathbb G_m$ must multiply that element
by the corresponding unit of $A$, using `Gm.affinePointsEquiv`. The
formulas `RepresentsAdjoint` and `RepresentsDilation` both use
`vectorPoints` to identify vectors with points. Commutation of the two
actions is required on **every** test scheme over the base.

`VectorActionStatement` asserts existence of such a pair and requires
that the adjoint action on affine points also commute with multiplication
by any $c\in A$, including nonunits. This module states the result
without proving it.

## Mathematical origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1, pp. 8–9, uses the affine Lie space, its algebra of
regular functions and scalar dilations for a split reductive group over a
field. See also §1.3.3, p. 11, for the Lie scheme of a twisted group, and
§2.1, p. 29, for the adjoint stabilizers. The source is
`ngo-2010-fundamental-lemma-published`, `Published - IHES 111 (2010).pdf`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The arbitrary-ring formulation is derived from `Lie.Adjoint` and
`Lie.VectorScheme`. It uses the left action convention of `SchemeAction`
and distinguishes the group action of units from linearity for all scalars.
