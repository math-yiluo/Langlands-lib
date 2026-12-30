# Normalization of the covering block trace by its box volume

Use the trace cover data in rank $r+1$. Select distinct finite places containing all non-tame finite places, with local trace charts $d_i$. Require compact open lifted levels away from this selection and infinity. Use Haar measures $\alpha$ on the infinite block, $dg$ on the split quotient, $\rho$ on its centre and $m_0$ on the positive real factor. Fix a nonzero split parameter $t$, a rational quotient central character $\psi$ inducing the specified full central character $\Omega$, and a cutoff $z$ for the rational central lattice.

For a window $W_0$ and complex number $a_0$, `BoxMass` requires that for each central test with measure $\rho$ and cutoff $z$, and every full covering Haar measure $\eta$, the projected box is measurable and its real volume times the split action factor equals $a_0$. This hypothesis is motivated by the comparison of split actions on a common measurable set. `TraceChart.integralVolume` gives the real volume $V_i$ of the inverse image of the linear integral subgroup in the selected chart.

Under this hypothesis `BlockMassStatement` supplies a nonzero $b$ satisfying
$$
 b\left(\prod_i V_i\right)\alpha_{\mathbb R}(\mathrm{kpBlockInfinite}^{-1}W_0)=a_0.
$$
The same $b$ gives the discrete weight $b\,(a u)$ on each genuine discrete summand in the indexing set with central action $\Omega$ and the required outside fixed lines. Here $a$ is the `DistributionBlock` product of selected character values and $u$ is the `ArchBlockValue` trace. The tensor factors must satisfy `kpTraceTensorFactors`, vanish off the projected levels away from the two blocks and equal one on the outside lifted levels. The operator integrates the normalized covering test with the specified cutoff average, as in `kpTraceTensorOperator`. The real value of infinite mass is taken to be zero.

## Proof

`compression_on_range` fixes the full Haar measure with its restriction to the range of the block map prescribed. The normalized split integral identity computes the orthogonal compression as a scalar multiple of the block operator. The scalar is `kpSplitActionScale`, which is unchanged on replacing the central test with another having the same central measure.

`blockMass` chooses this Haar measure using the finite kernel and open image of the block map, taking probability Haar measure on the compact tail. Use a zero reference test with the prescribed central character, measure and cutoff to define $b$. Its nonvanishing follows from the split action formula. Apply `BoxMass` and substitute the covering box product formula `kpTraceCoverBox` to obtain the stated normalization.

For a summand, extract models from `DistributionBlock` and the infinite subspace and operator from `ArchBlockValue`. The full central character gives the quotient action on this summand. The tensor is supported on the block range, and `kpSummandBlockTrace` computes the block trace as $a u$. The compression identity gives the desired weight.
