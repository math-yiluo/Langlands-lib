# Character evaluations on punctured disc loops

The lemmas in `NeutralKernel.Support.Disc` transport `sheetRotation` to
field-valued loop characters. The overlap description of a loop commutes
with changing its target group by naturality of the pullback adjunction.
Thus `loopCharacter_changeGroup` replaces evaluation of a transported loop
by evaluation of the original loop through the composite group map.

## Rotation on a sheet

Let $f$ map the test to the puncture, let $l$ be the chosen lift, and let
$\beta$ preserve $f$ and move $l$ by $\tau(h^{-1})$. The ring map $r$ from
global sections of the test to $F$ intertwines $\beta^*$ with the field
automorphism $\sigma$. In `loopRotation`, applying the map on units induced
by $r$ to the three sheet identities gives the following formulas.

* For a unit loop $y$ with sheet values $a_y(g)$, the translation law is
  $a_y(hg)=\sigma(a_y(g))$. The index uses the inverse deck transformation.
* For a group map into $K$ fixed by the induced action, every loop evaluates
  to a character $q$ with $q(sx)=\sigma(q(x))$. Indeed, composing the loop
  point with the group map produces a fixed point.
* For the column of a cocharacter $n$ followed by the sum of the actions,
  the value on $x$ is $\prod_g a_y(g)^{\langle x,\rho(g)n\rangle}$.
  The map on units preserves finite products and integer powers.

## Passage to the neutral model

`loopRotationFixed` restricts evaluation through the full fixed group to
the equivariant torus. A map into the fixed group from a group with
geometrically connected fibres factors through the neutral model. On this
source `loopCharacter_changeGroup` and the inclusion identity for the
factorization identify the two evaluations. Composing the neutral norm
with the inclusion into $K$ gives the sum of the actions, so the column
formula applies to the neutral norm as well.
