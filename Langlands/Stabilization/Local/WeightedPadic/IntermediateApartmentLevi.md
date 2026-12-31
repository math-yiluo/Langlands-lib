# Intermediate Levis in a common split apartment

Let $i:T\to G$ be maximal split in a connected reductive group. Suppose $i$ factors as $T\xrightarrow{t} M\xrightarrow{m} G$. For a cocharacter $\zeta$ of $T$ central in $M$ via $t$, `IntermediateApartmentLeviStatement` asks for a closed connected reductive subgroup $j:H\to G$ representing the centralizer of $i\circ\zeta$.

The `IntermediateApartmentLevi` data include a factorization of $m$ through $H$ and an inclusion $s:T\to H$ that is maximal split and compatible with both maps. Whenever $m$ represents the centralizer of another cocharacter $i\circ\xi$, the factor $M\to H$ must represent the centralizer of $s\circ\xi$ in $H$. Every automorphism of $G$ fixing $i\circ\zeta$ must restrict to an automorphism of $H$.

This internal statement isolates the subgroup and automorphism data for a face of a fixed apartment. In the wall case $M$ is the chamber Levi and the intermediate centralizer is the Levi of the common wall.
