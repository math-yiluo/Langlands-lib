# Rational root coordinates for the adjoint Borel model

`rationalRootModel` identifies the root functionals with the algebraic characters of the maximal split torus. It uses the uniformizer evaluation on the torus and the Lie weights of the Borel in the adjoint quotient. Every Borel root is either an indexed positive nonmultipliable root or half of one in a multipliable direction. The lattice pairing separates characters, which ensures uniqueness of the half.

The multiplicities of the indexed roots are defined by their Borel Lie spaces. For a root and its double, the proof compares both weights with their ambient weight spaces and applies `MultipliableRelativeRootMultiplicityStatement`. The opposite Borel comes from the opposite cocharacter and its radical has the prescribed rational point image. The relative roots and their signs follow Borel–Tits, *Groupes réductifs*, §5, pp. 95–101. [Borel–Tits](https://www.numdam.org/article/PMIHES_1965__27__55_0.pdf)
