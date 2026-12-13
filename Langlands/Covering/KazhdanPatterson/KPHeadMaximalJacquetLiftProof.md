# Maximal Jacquet modules of genuine lifts of segment heads

`kpHeadMaximalJacquetLift` applies `kpHeadMaximalJacquetLift_of_transfer`
with `AllFieldBZ.segmentHeadSquareIntegrable` and `kpJacquetTensorTransfer`.
The former supplies essential square-integrability and the scalar character
formula for linear segment heads. The latter transfers the linear Jacquet
calculation to the covered Levi.

Let $R$ be the rank of the base $\rho$ of $\Delta$ and $l$ the first block
size. The reduction transfers vanishing if $R$ does not divide $l$.
Otherwise the two linear factors have lengths $d_1=l/R$ and
$d_2=\operatorname{length}(\Delta)-d_1$. Transfer tests the triviality of
$\omega_\rho^{d_1}$ and $\omega_\rho^{d_2}$ on $\mu_n$. Their product is
trivial there by the hypothesis on the full head, so the first test alone
decides nonvanishing.

For a supplied metaplectic tensor realization with segment lifts,
nonvanishing forces divisibility. Transfer identifies each linear head up
to equivalence, and `HeadJacquet.segment_eq` recovers the segments. The
second starts at $\rho$ and the first starts at its twist by $d_2$.
