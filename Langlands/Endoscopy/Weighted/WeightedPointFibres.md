# Point fibres with variable stabilizers

Let $C$ be a groupoid with finitely many isomorphism classes and finite automorphism groups. Let $p$ be an object label in $I$ invariant along arrows. For an injection $a:J\to I$, `PointFibres.restrict` takes the full subgroupoid on the objects with label in the image of $a$. It equips this subgroupoid with the representatives required in `TwistedCellCounts`.

Indeed, inclusion is fully faithful, so it embeds the skeleton and preserves all automorphism groups. For each $j$ keep the representatives on the skeleton of $C$ at which $p=a(j)$. Every object of the subgroupoid is isomorphic to one of these representatives by invariance. Two representatives that become isomorphic have the same original class, and then injectivity of $a$ gives equality of their indices. Summing over this subtype of the skeleton gives `mass_restrict`,
$$
  m(j)=\sum_{[x]\, :\, p(x)=a(j)}\frac{1}{|\operatorname{Aut}_C(x)|}
      =\operatorname{weightedCard}_C(\mathbf{1}_{p=a(j)}).
$$
For a singleton index this computes the cardinality of the full subgroupoid with one prescribed label (`fibre_card`).

Now let $w$ take values in $\coprod_{l\in S} T_l$. Restricting along $t\mapsto (l,t)$ and summing the preceding formula over finite $T_l$ counts exactly the objects whose first coordinate is $l$. This follows by interchanging the finite sums and evaluating the sum of indicators on each class (`card_restrict_sigma`).

`slice` first takes the product with the discrete category on $n$ elements and then makes this restriction. Multiplicativity of weighted cardinality, with constant weight one on the discrete factor, multiplies the two formulas by $n$ (`slice_mass` and `slice_card`). This allows the multiplicities in `GlobalTwistFibres` to be applied directly to individually weighted chamber hits, with the automorphism order of each class retained throughout.
