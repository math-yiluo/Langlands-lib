# Support induction at closed points of minimum affine dimension

`ClosedInductionStatement` works over an algebraic closure $K$ of a finite
field of characteristic different from $\ell$. Let $g\colon G\to S$ be a
map of separated finite type $K$-schemes, with $S$ topologically Noetherian
and equipped with the middle perverse cut. Let $C$ be a retract of $A$.
Require `SplitPerverseDegrees` for $A$ and `VanishingSteps` for $C$. For a
commutative group, character and family of operators on $A$, require the
retract criterion `FreeCharacterStalks`. Fix an endomorphism of $g^*A$
commuting with the pulled-back operators. The family enlarged by the
character scalars still commutes after pullback.

Take a smooth commutative group scheme $P$ of relative dimension $d$ on
$S$ and an open subset $W$. The parameter $G$ and the group $P$ may be
specified independently. The statement gives a finite partition by exact
supports in all perverse degrees and a perverse sum for $C$. For each
occurring support $Z_i$ meeting $W$, it gives a generic point $x_i$, the
dimension $n_i$ of the support, and the minimum $\delta_i$ of the affine
dimension there, attained at $x_i$.

After specifying any further open neighbourhoods of these generic points,
one can choose closed $K$-points $y_i$ in those neighbourhoods and in
$Z_i\cap W$ with the same affine dimensions. They satisfy `SupportRowAt`,
so ordinary degree $-n_i$ detects the perverse occurrence degrees of
$Z_i$. The other rows at $y_i$ can receive contributions only from strictly
larger supports. One can choose coordinates on the total stalks of $C$
compatible with the perverse sum before choosing the cap actions.

Suppose the finite dimensional ambient stalks at the $y_i$ carry
scalar-compatible free exterior actions with finite dimensional generator
spaces $V_i$ of ranks $2(d-\delta_i)$ and local lifts equivariant for the
enlarged family. `ClosedCapRows` gives free actions on the stalks of $C$
compatible with both retract maps. It also gives scalar-compatible row
actions lowering perverse degree, identified by `SupportCapBlock` with the
corresponding blocks in the chosen coordinates. For these actions require
`HasRowSpecialization` for every strictly larger support, from its degree
$-n_t$ at $y_t$ to all its rows at $y_i$. Under this hypothesis the row of
$Z_i$ at degree $-n_i$ is free and `FreeSupportAction` holds for $Z_i$.
The specialization data include monodromy, a split fixed image and cap
transport. They are a separate geometric input even when both points are
closed.

The argument combines the minimum in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §7.1.5 and Proposition 7.2.2, pp. 112–114, the character
variant 7.2.3, p. 114, and the induction of §7.7, pp. 127–131. The choice
of closed points is motivated by the use of points over finite fields on
p. 128. The support filtration uses a splitting of the complex and local
lifts of the generators without requiring an equivariant splitting.
