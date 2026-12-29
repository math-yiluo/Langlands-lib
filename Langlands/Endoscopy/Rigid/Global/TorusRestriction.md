# Restriction and cancellation in the local rigid pairing

This is the local calculation with the two tori in the proof of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), Proposition 4.4.1. The pairing convention is that of Kaletha, *Rigid inner forms of real and p-adic groups* (2016), Corollary 5.4 and equation (5.1).

A morphism from a torus pair $T$ to a reductive pair $X$ gives a map of their plus lattices. `torusRestriction` precomposes a character with this map. To prove `pairing_restrict_torus`, represent the class on the torus by its torsion cocharacter and choose a representative in the cocharacter lattice of the quotient. The extension property of the reductive family identifies the image of the class after abelianization. Evaluation at its cocharacter then gives exactly the restricted character.

`corrected_pairing` also uses a map from $T$ to another torus pair $U$. Suppose that on the quotient cocharacters of $T$ the element $t$ for $U$ pulls back to the product of $s$ and the restriction of the central element $y$ for $X$. For a rigid class $x$ on $T$, torus functoriality writes the pairing of its image with $t$ as $\langle x,s\rangle\langle x,y|_T\rangle$. The positive correction from $X$ cancels the second factor in the inverse, leaving $\langle x,s\rangle^{-1}$.

In the intended application $T$ is the simply connected covering torus, $U$ the original centralizer torus, and $X$ the simply connected group paired with its center. The lemma requires the maps of pairs and the equality on cocharacters explicitly. It proves the cancellation independently of the geometric construction of those maps.
