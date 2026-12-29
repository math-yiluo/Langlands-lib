# Diagonal characters of the rigid torus lattice

This is the torus calculation used in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), §4.4, proof of Proposition 4.4.1. It combines the sum in Corollary 3.7.4 with the local character pairing from Kaletha, *Rigid inner forms of real and p-adic groups* (2016), Corollary 5.4.

For $Z\to S$ with quotient $\bar S$, write $Y$ and $\bar Y$ for the cocharacter lattices. `completedTorusPlus` identifies the quotient $\bar Y/I_vY$ in geometric coordinates with its counterpart over the completion. The augmentation subgroup for a decomposition group is contained in the full augmentation subgroup. Thus `torusPlusProjection` maps the local quotient to $\bar Y/IY$, and precomposition gives `torusDiagonal` on complex characters. Its value on a cocharacter after base change is the original character's value on that cocharacter.

`torusPlacePairing` uses the normalized local torus family over the completion. `torusPlacePairing_equiv` computes this pairing on classes coming from torsion cocharacters by cancelling the local isomorphism with its inverse. For a finitely supported family, `torusPlacePairing_product` applies the character to the sum of the images in $\bar Y/IY$. The proof transports the family to cocharacters and expands the sum on their finite support.

Given a global torus family compatible with localization, `TorusFamily.Localizes.pairing_product` gets product one for localizations of a single class and a single diagonal character, since the sum obstruction vanishes. `pairing_finite` allows the character to vary with the place and uses finite support of the localized classes.
