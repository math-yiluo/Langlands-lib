# Full opposite induction at fixed Aubert rank

`rationalFullRankInductionIso` lifts the connected comparison of opposite
induction and duality to the signed terminal extensions. This is a derived
comparison motivated by AGIKMS v3, Appendix B.2–B.5.

Write $Q$ for the opposite parabolic, $P$ for the standard one, and $M$
for their common full Levi. The distinguished involution belongs to $M$.
In connected coordinates the two parabolics, radicals and Levi must match
the rational ones. Suppose the restriction of a smooth $M$-representation
has finite length and Aubert rank $t$, with $t\leq |K|$ for the standard
Levi subset $K$. Write $d_G$ and $d_M$ for the respective numbers of simple
roots. The isomorphism is natural on this full subcategory and has the form

$$
C_{d_G-t}(i_Q A) \simeq \chi_z\otimes i_P(W_{d_M-t} A).
$$

Here $C,W$ are the ambient and Levi full terminal functors. The character
is trivial on the index-two subgroup and takes value $z$ on its other
coset. The scalar $z$ is `rationalExteriorSign`, the sign on the complement
of the embedded Levi roots in the ambient simple roots for the conjugated
face. Reducible restrictions are allowed. The construction requires the
rational exactness hypothesis and equality of the lengths of the two
connected face functors on irreducibles, the compatible face action and
standard Levi action, and coordinates for both terminal extensions. The
ambient automorphism in these coordinates must realize conjugation by the
distinguished involution.

The proof obtains involutivity from this conjugation equation. It identifies
the projected transports on each composite separately. On the source this
means opposite induction followed by terminal transport, and on the target
it means Levi terminal transport followed by standard induction. In the
Levi homeomorphism used by the induction charts, `coefficient_square`
specializes `rationalRankMate_component` to a self-transport. `compSquare`
transfers its signed identity to the composite charts. The forward map of
`rationalRankInductionIso` is the same mate, so `ChartFunctor.lift` gives
the full natural isomorphism using $z^2=1$. The comparison retains the
character twist and makes no choice of irreducible summand labels.
