# Detecting the global plus torus at the chosen places

This descent criterion combines Condition 3.3.1(4) and the diagonal of §4.1 in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018). It is useful for the common geometric point on a covering torus in the proof of Proposition 4.4.1.

Let $Y\to\bar Y$ be the map of cocharacter lattices for a torus and its quotient by a finite subgroup. `torusPlaceCoordinates` regards a local plus point as a character on $\bar Y$ using the embedding at that place. This map is injective because extension of the geometric lattice is an isomorphism and the plus lattice is a quotient. On a diagonal point it gives the same character at every place.

Assume that the chosen decomposition groups cover every finite Galois quotient, as follows from an admissible tower. `iSup_augmentationAt` proves that the global augmentation subgroup is the sum of the local ones for any action through a finite quotient. Indeed, each difference $\sigma y-y$ can be realized using a local automorphism with the same image in the quotient.

Choose a finite quotient through which the action on $\bar Y$ factors. A character represented at every place by a local plus point kills each local augmentation subgroup by compatibility of the lattice with completion. Hence it kills $I_\Gamma Y$ and factors uniquely through $\bar Y/I_\Gamma Y$ by `existsUnique_torusPlus`. Thus `torusDiagonal_iff` characterizes the image of the diagonal by equality of the geometric characters.
