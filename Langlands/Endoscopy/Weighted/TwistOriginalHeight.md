# Iwasawa heights before centralizer descent

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3, pp. 142–144, the twisted heights on the ambient group are compared with the heights on the connected centralizer. The ambient part has a description using only the original twisted Levi model, a root realization and the Levi torus in this realization.

`TwistedLeviModel.originalHeight` uses the cocharacter Iwasawa theorem for the reductive integral models of the group and its Levi. The hyperspecial intersection and the automorphism on the Levi come from the twisted model. `originalWeight` evaluates the twisted weight on this height family.

`leviHeight_eq` compares with any second height datum in the same realization whose automorphism and character pairings agree with the Levi torus. The equality of pairings on cocharacters extends to their real span by linearity. The fixed characters then determine the projected height by separation. For `height_eq`, a regular cocharacter in each chamber identifies the two unipotent subgroups. A decomposition for one datum is therefore valid for the other whenever the embeddings agree. Both heights give the same Levi height there and vanish outside the chambers.

`CoverCells.originalWeight_eq` applies this calculation to the ambient part of the actual heights used for descent. It keeps the root realization and Euclidean structure fixed throughout.
