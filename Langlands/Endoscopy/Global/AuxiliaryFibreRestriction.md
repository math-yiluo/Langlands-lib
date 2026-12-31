# Restriction of the central projections on the common auxiliary group

`AuxiliaryDualFibre.commonOfOnTori` constructs `Common A B` given the dual
model and central projection of the fibre product and the two continuous
injective maps over the Weil group. Its remaining hypotheses are compatibility
on maximal tori for the projections and the first composite, normalization
on splitting sections, agreement on the original dual group, and generation
by this group and the centre. `compatibleOfOnTori` supplies generation by
the two auxiliary images. `restriction_of_onTori` supplies both identities
on the full Weil groups by applying `kernel_left` and `kernel_right`.

## Why restriction follows

Consider a map $p:H'\to H$ of auxiliary groups and $k:Z'\to Z$ of their
central tori, commuting with both inclusions. Write $i$ for the corresponding
map in the opposite direction on Weil forms, and $P,P'$ for the projections
to the duals of $Z,Z'$. We show
$$
  P'(i(x))=P(x)\circ X_*(k).
$$
This uses the character argument of `CanonicalExtensionProof` for two
central projections, with a general commuting square on kernels.

1. The witness of `OnTori` supplies $r:T'\to T$ inducing $p$ on the chosen
   maximal tori. Both central inclusions factor through these tori by
   `relativeMaximalTorusCentralFactor_comp`. The factorizations $l:Z'\to T'$
   and $m:Z\to T$ satisfy $r\circ l=m\circ k$ by monicity of the inclusion
   of $T$. The `torus` fields of the projections therefore give the desired
   identity on the embedded dual of $T$.
2. For each cocharacter of $Z'$, evaluation of both sides on the dual group
   gives continuous complex characters. Multiplicativity follows from the
   cocycle identities since the Weil component is trivial. Their quotient
   is trivial on the dual torus, which is diagonalizable and self-centralizing
   by `DualModel.isDual`. The dual group is connected and polynomially defined.
   Hence `MatrixGroupCharacter.eq_one_of_trivial_on_centralizer` makes the
   quotient trivial everywhere. Evaluation on all cocharacters gives equality
   on the dual group.
3. For general $x$, take the element $y$ of the normalized splitting section
   above the Weil component of $x$. Both sides are trivial on $y$ by `SplitMap`.
   Apply the cocycle identities to $x=(xy^{-1})y$ and use the result on the
   dual group for $xy^{-1}$.
