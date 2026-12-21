# Central cocharacters of the singular product centralizer

Let $F$ be a field of characteristic zero, $d\in F$ a nonsquare and $E=F[\eta]/(\eta^2-d)$. Write $T_E$ for the norm-one torus. `SL2ProductEllipticStatement` asserts that every $F$-cocharacter

$$\mu\colon \mathbf G_m\longrightarrow T_E\times SL_2$$

whose image is central is the trivial homomorphism. Centrality uses `GroupScheme.IsCentral`, so it is tested after arbitrary pullbacks.

This is the split-center calculation for the product example of `SL2ProductStatement`, derived from the ellipticity criterion in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §3.1, in the setting of §9.5. In particular a central cocharacter of the representing group remains central in the ambient group since it is already trivial. The assertion concerns the center. The second special linear factor itself has nontrivial cocharacters.
