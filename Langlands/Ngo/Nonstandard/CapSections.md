# Linear cap operators from pairings on sections

Ngô's diagonal construction in §§7.4.7–7.4.9 and the specialization
argument of Proposition 7.7.4 use the action of a Tate module on cohomology.
This module gives an internal step for the action on the total stalk,
before taking its diagonal blocks. The input consists of maps on **ordinary**
cohomology sheaves. Producing them from the geometric cap product is a
separate problem.

For three modules `T`, `M`, `N` on the pro-étale site, start with a natural
pairing of their underlying presheaves of abelian groups. `IsCapPairing`
requires that multiplication by a continuous coefficient function valued in
a finite intermediate field can be moved from either argument to the output.
On a Noetherian base, `IsCapPairing.exists_unique` produces a unique bilinear
map of the three fibres over the algebraic closure of the ℓ-adics, characterized
by evaluation on germs from a common pointed object.

The proof adapts the stalk argument of `CondensedQbarPairingProof` to three
distinct modules. Use the lax monoidal structure on the presheaf fibre,
then transport the resulting pairing through the comparison with geometric
evaluation. Additivity follows on pure tensors. To check scalar multiplication,
represent the two inputs on a common object and use the coefficient action on
germs. Each scalar lies in the finite extension it generates, so a constant
function suffices. Common representatives also prove uniqueness.

For pairings from degrees `m` to `m - 1`, `IsCapPairing.Computes` prescribes
the action on homogeneous germs for the given family. The theorem
`exists_unique_total` inserts each bilinear output in degree `m - 1` and
extends over the direct sum by its universal property. Induction on this sum
proves uniqueness. `Computes.germs` gives `HasLinearCapsOnGerms`, hence the
residue equivariance proved in `DiagonalGerms` applies.
