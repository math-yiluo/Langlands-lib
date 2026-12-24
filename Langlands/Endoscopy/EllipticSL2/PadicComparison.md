# Elliptic p-adic transfer to genuine and auxiliary tests

Let $F$ be a p-adic field, $d$ a nonsquare, $E=F[\sqrt d]$, $T=E^1$, $\psi$ a nontrivial additive character and $t\in F^\times$ the pinning parameter. Let $\mu$ and $dt$ be Haar measures on $\mathrm{SL}_2(F)$ and $T$. Use the normalization of [PadicTransfer](PadicTransfer.md) with its quadratic Tate factor, in the coordinates of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, §§2.2, 2.5 and Example 3.37. The auxiliary comparison uses the conventions of his *Covers of reductive groups and functoriality*, Proposition 4.5.1, Remark 4.5.2 and §4.7.

We compose ordinary transfer with the linear equivalences of [ComparisonTests](ComparisonTests.md). `padicGenuineTransfer` takes values in genuine Schwartz–Bruhat functions on the pullback cover. `padicAuxiliaryTransfer` uses any continuous character $\rho$ of $E^\times$, which is automatically locally constant, and returns tests transforming by $\rho$ on scalars, with compact support modulo those scalars. `padicTransfer_comparison` identifies the latter map with the former followed by `testComparison`.

Fix any non-norm representative and compatible regular measures. `transfersRoot_iff_eq_padicGenuineTransfer` characterizes the output among **all** genuine tests by the regular orbital identities. `transfersAuxiliary_iff_eq_padicAuxiliaryTransfer` does the same among all auxiliary tests given $\chi$-data, a torus character satisfying the parameter identity, and the auxiliary pinning parameter. Apply the ordinary test-space inverse equivalence and use the corresponding characterization in `PadicTransfer`. For the auxiliary case the equality `auxiliaryComparison_lift` identifies the two descriptions of the lift.

The image criteria `mem_range_padicGenuineTransfer` and `mem_range_padicAuxiliaryTransfer` are respectively
\[
  G(q^{-1})=G(q)\quad\text{for all }q\in\widetilde T,\qquad
  A(y^{-1})\rho(y)^2=A(y)\quad\text{for all }y\in E^\times.
\]
They transport [the ordinary image theorem](NonarchimedeanImage.md) along the bijective lifts using the inversion calculations of `ComparisonTests`.
