# Descent of a generic toral lift

Consider compatible fields $F\subset E\subset T\subset L$ where $F$ and
$E$ are the quotient and cover function fields at the chart `true` of a
diagonal model. Assume $T/F$ is Galois, $L/F$ is normal, and the maps from
the constants and the cover chart into $L$ factor through their maps to $T$.
Let $G$ be a generic lift over $L$. Suppose a toral vector $Y$ over $T$
becomes the vector of $G$ in $L$, and a character action of
$\operatorname{Gal}(T/F)$ recovers the action of $G$ on composing with
restriction from $\operatorname{Gal}(L/F)$.

`GenericLift.descend` constructs a generic lift over $T$ with this vector
and action. Here are the checks for the fields of `GenericLift` from
`DiagonalToralLift`.

* Regularity follows by mapping an alleged zero to $L$. For `descend_image`,
  the chart evaluation commutes with the inclusion by `LeviQuotientChart.point_comp`.
  Both generic points agree after inclusion by `genericPoint_generator` on
  each generator, using the tower from the cover chart. Injectivity gives
  the claimed quotient value over $T$.
* The cover extension is Galois by `deck_isGalois`. Transitivity of
  restriction to $E$ gives `projection_restrictNormal`. Lift a Galois
  automorphism of $T$ to $L$ to recover the same prescribed Weyl coset.
  Equivariance follows by comparing evaluations in $L$ under this lift.
* For `descend_elliptic`, restrict the elliptic witness over $E$ to $T$,
  which is also Galois over $E$. Restricting scalars to $F$ commutes with
  this operation, as can be checked on elements after inclusion in $L$.
  Hence the witness acts by the same elliptic Weyl element.

`descend_action` records compatibility of the resulting action with the
original one. The argument applies to any such tower with the indicated
vector and action, without a degree bound on $T$.
