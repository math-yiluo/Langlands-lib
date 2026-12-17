# Nonconstant imaginary twists of interval blocks in the continuous trace

`IsKPIntervalTwist u` uses the interval parameters of `GeneralLinearResidualIntervalHeckeSpectrum`. Let $E$ be a real normed vector space. Fix positive integers $m_i,d_i$ with $\sum_i m_i d_i=r+1$, nonzero complex entries $a_{ij}$ for $1\le j\le m_i d_i$, a real $q>1$, and a nonzero real linear map $L$ from $E$ to the hyperplane $\sum_i m_i d_i s_i=0$. The required multiset at $x$ consists of

$$a_{ij}\exp(-\mathrm i\log(q) (Lx)_i).$$

The map may have a kernel. The hyperplane describes the fixed weighted sum of imaginary parameters. This internal condition allows one to apply `KPIntertwinedWordTrace` to block spectra and their positive powers.

* `full` takes the identity map on the hyperplane for at least two intervals, using its dimension to show that this map is nonzero.
* `of_blocks` starts with a multiset for each block and an identity expressing the entire family as the sum of their phase translates. Choose an ordering of each constant multiset and use `coe_intervalEigenvalues` to recover the formula.
* `power` raises every entry to a positive integer power $n$. It replaces $a_{ij}$ by $a_{ij}^n$ and $L$ by $nL$, which is still nonzero.
* `rotating` chooses a nonzero coordinate of $L$ and one entry of that block. Its phase is given by a nonzero functional, so it supplies `KPRotatingRoot` for any density. `continuous_scalar` composes continuity of the standard interval Hecke scalars with continuity of $L$ when $E$ is locally compact.

`KPDiffuseWordExpansion.of_interval_series` applies these last two facts to a countable series of Haar integrals of intertwined word traces. If the unramified parameters form such families at each good place, the expansion is diffuse at every good place under the operator norm bounds, scalar action on the test range, trace class condition and empty-word convergence of `of_operator_series`. The occurrence of these parameters and operators in a spectral formula remains a separate question.
