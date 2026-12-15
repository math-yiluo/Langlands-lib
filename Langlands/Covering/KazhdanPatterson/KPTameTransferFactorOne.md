# Absolute transfer factor in torsion coordinates

`kpTameTransferFactorOne` proves `KPTameTransferFactorOne F E d m` for a finite extension of characteristic-zero nonarchimedean local fields with compatible valuations. Let $y$ generate $E/F$ and satisfy $y^a=1$ with $a$ a unit in $F$'s valuation ring. In restriction of scalars for a basis $b$, let $s$ be the image of $yI$ and $u$ the image of $z\in\mathrm{GL}_m(E)$. Suppose $g=su$ is a topological Jordan decomposition, $g$ is regular semisimple and restriction of scalars is a topological group isomorphism onto the centralizer of $s$. Then

$$
\Delta_F(u)=\Delta_F(g)\,\mathrm{inductionTransferFactorOne}(b,z).
$$

Here $\Delta$ denotes `kpWeylDiscriminantFactor`. The proof applies `kpTorsionCoordinateWeyl` to a single field. The column basis realizes the action of $g$ as that of $yI\cdot z$. Powers of $g$ tend to $s$ along the sequence supplied by `IsTopologicalJordanDecomposition.tendsto_part`, so the corresponding powers in the centralizer coordinates tend to $yI$. The generating hypothesis gives surjectivity of polynomial evaluation. Thus $\Delta_F(g)=\Delta_E(yI\cdot z)=\Delta_E(z)$ by invariance of the Weyl discriminant under central scalars. This common factor is positive by regularity of $g$. The normalized absolute value of the field norm equals the normalized absolute value over $E$, giving the stated identity by cancellation in the definition of the transfer factor.
