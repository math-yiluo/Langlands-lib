# Conjugation of selections

`Sel.Invariant e J` says each element of `J` normalizes the subgroup of `e` and preserves its selection under conjugation. This formulation uses `MovesGroup` from `CuspidalInduction.Movement` and the predicate `Sel.Moves` from `LocalCenter.Selection`. The latter compares all modules related by a conjugating linear equivalence.

The homomorphism `conjHom` restricts inner conjugation. Pullback along its inverse gives `shift`. The equivalence `Conj` preserves simplicity by the subrepresentation lattice isomorphism `Carries.subIso` from `CuspidalInduction.MoveSimple`. Composing an intertwiner into the source with the conjugating equivalence gives an intertwiner from the shifted module. This preserves nonzero occurrences, and works also after restricting along corresponding subgroup inclusions. Applying the construction in both directions proves `Sel.Moves.up`.

For compact groups of invertible pro-order, `Sel.Moves.act` compares the two projectors through the given conjugating equivalence. By `Components.ext` from `CuspidalInduction.SimpleTest` it suffices to test the equality on images of simple objects. Each such image and its translate are both fixed or both killed by `LocalCenter.Action`.
