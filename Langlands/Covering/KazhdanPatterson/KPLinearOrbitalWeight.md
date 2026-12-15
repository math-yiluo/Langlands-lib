# Orbital matching and prescribed weights at the displayed finite places

Let $K$ be a number field with a primitive $n$th root of unity and $n>0$.
Take rank $r+1>1$ and twist $c$ satisfying the first Mezo assumption. Use
the finite-place twisted cocycles with the Steinberg defect identity and a
faithful coefficient character. Fix bicontinuous completion identifications
and suppose the additive adelic quotient is compact. Let $V$ be a finite
set of finite places with tame complement. Give the covers at $V$ local
splitting data and arbitrary Haar measures $\mu_v$.

For any family of anti-genuine Schwartz–Bruhat tests $\widetilde f_v$,
`kpLinearOrbitalWeight` gives one family of ordinary tests $f_v$ together
with nonnegative Haar ratios $s_v$. They satisfy three identities.

* The projection pushes $\mu_v$ to $s_v$ times `kpLinearCompletionHaar`.
  The unscaled test $f_v$ satisfies `KPLinearOrbitalMatch` with
  $\widetilde f_v$, namely the normalized orbital integral identity at
  every $x$ with $x^n$ regular semisimple, using the twisted star of $x$.
* Writing $a_v$ for `kpMatchedTraceScale` with Haar ratio $s_v$, one has
  $(\sqrt{n^{[K:\mathbb Q]}})^{r+1}\prod_{v\in V}a_v=\prod_{v\in V}s_v$.
* The scaled tests $a_v f_v$ satisfy `KPLinearMatchedWeight` with the
  original covering tests. This gives the prescribed linear coefficient
  for every compatible cuspidal index and local character lift family,
  simultaneously for all level labels, level values and infinite kernels.

`kpLinearOrbitalMatch_exists` uses properness and surjectivity of the
projection for the Haar ratio and `kpMatrixPowerTransfer` for the ordinary
test. `kpLinearTraceTransfer_of_orbital` applies `KPStarOrbitalMatch.averaged`
and `kpLiftTrace_of_averagedMatch` in completion coordinates, where the
pairing is the inverse Hilbert pairing. After choosing the local tests and
ratios, the product identity follows from `kpMatchedTraceScale_product`.
The local trace identities give the coefficient by `kpLinearWeight_of_transfer`.
