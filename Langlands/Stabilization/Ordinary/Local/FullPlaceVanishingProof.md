# Three projections and a common Tate class

`Langlands.Stabilization.Ordinary.Local.fullPlaceVanishing` proves
`FullPlaceVanishingStatement`, the criterion for the vanishing in Arthur,
*A stable trace formula III*, §8, Lemma 8.1, pp. 118–123, at three
identified places. It applies `torusNormVanishing` to the three idèle
insertions `FullPlace.inclusion` and to the map $L$ given by
`FullPlace.readThree`.

* Take the class normalized at the first place given by
  `fullPlaceInsertion`. It is a Tate class. By `fullPlaceConjugacy` the
  same class is normalized at each of the other two places. By the last
  assertion of `fullPlaceInsertion` at each place, the image of the class
  under each insertion in the cohomology of the idèle class group equals
  the prescribed global class $c_{E/F}$. So the three images agree.
* Tensor the insertion and projection identities of `fullPlaceInsertion`
  with the identity of $D$. This gives the private lemmas `read_same` and
  `read_other` on invariant tensors. For any $y\in T$, inserting
  $t^{-1}y$ at the three places thus gives respectively $(y,0,0,0)$,
  $(0,y,0,0)$ and $(0,0,y,0)$ after applying $L$. The last component is
  zero by the last condition of `FullPlace.Retained`.
* The equivariant projection commutes with the group norm. Its value on
  a pure tensor is computed by the finite idèle coordinate at the place,
  as shown in `read_norm`. Each of the three norm coordinates is
  continuous, as the composite of that continuous coordinate map with the
  continuous local norm of `FullPlace.Retained`. Each vanishes on idèles
  satisfying `away`: the place lies in $S$, where these idèles have
  coordinate one. The corresponding properties of the last component are
  hypotheses of the statement.
* Finally, apply `torusNormClosure` to the adelic tensor $y$ in the norm
  hypothesis for $B$. The image under $L$ of its norm lies in the closure
  of the image of the invariant principal tensors, and its last
  coordinate is $b$ of that norm, which lies in $B$. This supplies the
  point of the closure required by the vanishing criterion.
