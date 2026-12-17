# Stable toral labels and lifts

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §7.1, pp. 1809–1811, passes from the successive
graded coefficients to fixed Weyl orbits. In the unramified lattice
case considered here the automorphism on characters comes from
$\operatorname{Gal}(\bar k/k)$, while a tame operator acts on each
coefficient at its own depth as in §6.2, p. 1796.

`LabelOrbit.Admissible` asks that an orbit have a representative
satisfying `ToralAdmissible`. `LabelOrbit.InPiece` at $r$ asks that
all depths of some representative be at least $r$. This last condition
is independent of the representative because the Weyl action preserves
the indices. The corresponding assertion for toral points follows by
precomposition on the lattice. If a point has an admissible label,
then all character values have valuation at least $r$ exactly when
all label depths are at least $r$. For the empty list the point is
zero. Otherwise the first coefficient is nonzero, so a strict increase
of the lower bound above the first depth would kill that coefficient.
The remaining depths are larger by admissibility.

## Equivariance and the forward map

Assuming `TameEquivarianceStatement`, `ToralSteps.change` transports
the graph under a root datum automorphism paired with a realizing
field automorphism. Induction on the list uses equivariance of
reduction on each character. Injectivity on graded coefficients
preserves the zero tests defining the remaining roots, and the two
conditions for the derived projection transport by the lattice and
field maps. `HasToralLabel.change` adds preservation of regularity.

`ToralOrbit.Stable.label` assumes the automorphism correspondence,
the section identity and the toral algorithm, with the Weyl order
invertible in $\bar k$. It produces the unique label orbit of a
regular fixed orbit and shows that it is admissible and fixed. To
test an arbitrary representative of the label, move the point by the
same Weyl element. Its transform lies back in the original orbit, so
uniqueness identifies the transformed label orbit. This construction
respects every filtration bound.

## Lifting

`ToralLiftStatement` is a separate assertion before passage to the
quotient. Fix a finite group $H$ of automorphisms of the root datum
containing the ambient Weyl group, with $|H|$ invertible in $\bar k$.
Every admissible list should have a regular lift with that list as
label, fixed by every combined transformation from $H$ and a realizing
tame automorphism which fixes the list. This strengthens the lifting
needed for the surjection in §7.1 by retaining the stabilizer of a
representative. The finite group condition permits averaging over
lattice transformations.

`LabelOrbit.Stable.lift` proves the implication from this assertion
to lifting fixed label orbits whenever the lattice action lands in
$H$. For a representative of the lifted orbit obtained by a Weyl
element $u$, act on the corresponding label by the tame operator.
Fixedness supplies a Weyl element $v$ bringing the transformed label
back. Then the lattice transformation $v\rho(\gamma)u$ and the field
automorphism together fix the initial list, hence also its chosen
lift. This proves fixedness for every representative and gives the
same filtration comparison as above. This is an existence assertion for the lifted orbit.
