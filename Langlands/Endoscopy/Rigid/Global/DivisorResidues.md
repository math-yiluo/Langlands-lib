# Reduction of global cocharacter classes

In Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.7, the rightward map at the top of the
first diagram in Theorem 3.7.3 reduces coefficients modulo the cocharacter
lattice of the source torus. For a quotient by $Z$, the resulting coefficient
group $\bar Y/Y$ is the lattice description of $X^*(Z)^\vee$.

`PlaceSystem.residues` constructs the underlying map to finitely supported
families in this quotient for arbitrary stable inner coefficients. It first
localizes and then reduces the orbit sums. This works since stabilizer
augmentation lies in full augmentation, and each full augmentation generator
$\sigma y-y$ for an inner coefficient $y$ is itself inner.

`residues_class` computes a coordinate on any representative $f$ as the
class of $f(\dot v)$. Indeed, the transporter at the chosen lift is the
identity. The other positions in the orbit lie outside the chosen lifts
and contribute inner coefficients. All other orbits contribute zero.

The support is contained in the support of the localizations. Summing the
residues there is reduction of the sum in the full augmentation quotient.
The latter vanishes by `sumMap_localizations`, proving `degree_residues`.
The additional conditions at infinite places require the Galois action at
those places and are separate from this calculation.
