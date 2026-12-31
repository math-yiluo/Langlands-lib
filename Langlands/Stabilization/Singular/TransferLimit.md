# Extension of signed transfer by continuity

`TransferLimitStatement` is a continuity argument for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Conjecture 5.5 on p. 380, Conjecture 6.10 and (6.10.1) on p. 384, and §§9.2–9.3 including (9.3.1) on pp. 392–393.

Fix a number field $F$ and affine groups $G,H$ locally of finite type with their canonical point topologies and right invariant adelic Haar measures. Take a `SemisimpleDatum` for each. In particular both target derived groups are simply connected, the inner forms are connected reductive with represented derived groups, and each reference section has a represented connected reductive centralizer and a represented centralizer in the derived group. On each adelic locus fix a family of centralizer and quotient measures `RegularOrbitalMeasures` compatible with the chosen Haar measure.

Fix local factors $\Delta_v$ on the ordinary classes for $G$. An `IsLocalProductPair` consists of two product tests as in `FactoredTransferStatement` whose local signed sums agree at every place, using $\Delta_v$ on $G$ and factors one on $H$. The product description requires `OrbitMeasureSystem` on both sides, including reference points, integral conjugacy and the unit and centralizer box normalizations. The levels and systems can vary between pairs. Their adelic quotient measures must be the fixed ones.

`IsTransferLimit` requires the pair $(\varphi,\psi)$ to belong to the closure of the complex span of these pairs for the product of the two supremum norm topologies. The closure and span are taken in spaces of continuous functions supported in two fixed compact sets, which may be chosen for the pair. In particular this condition permits simultaneous approximation of tests having joint archimedean dependence.

For the first datum $r$, fix a connected reductive centralizer in the reference derived group, an isomorphism of the relative and centralizer component groups, adelic evaluations and a parameter $\kappa$. Suppose each character $\omega_b$ satisfies `HasAdelicObstruction` and the factors satisfy `IsObstructionNormalization` for these data. For every pair satisfying `IsTransferLimit` and every choice of representatives,
$$
SO(\psi)=\sum_b \omega_b(\kappa)e(b)O_b(\varphi).
$$
The stable orbital value is the same for all such partners of $\varphi$, even with different representatives. This is an implication for the indicated closure. Existence of approximating pairs for a prescribed smooth transfer is a separate question.
