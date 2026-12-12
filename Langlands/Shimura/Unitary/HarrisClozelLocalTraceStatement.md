# Detecting the twisted trace near one regular point

`Langlands.Shimura.ClozelPadicPlace.HarrisClozelLocalTraceStatement` is the
local nonvanishing input to the choice of finite-place tests in Clozel's descent.

Let \(k\) be a nonarchimedean local field of characteristic zero and \(E\) a
quadratic extension, also a nonarchimedean local field, with its module topology
over \(k\). Take a nonidentity involutive \(k\)-automorphism \(c\) of \(E\).
For any natural number \(n\), including zero, put \(G=\mathrm{GL}_n(E)\),
with its units topology and Borel measurable space. Write \(J\) for the
antidiagonal matrix of ones. The automorphism induced by `quasiSplitInvolution`
is \(\theta(g)=J(c(g)^{\mathsf T})^{-1}J\). A point \(x\) is regular here when
\(x\theta(x)\) has separable characteristic polynomial over \(E\).

Fix an irreducible admissible complex representation \(\rho\) of \(G\), an
isomorphism \(I\colon\rho\simeq\rho\circ\theta\) and a Haar measure \(\mu_G\).
The statement asserts the existence of a regular \(\delta\) such that **every**
open neighbourhood \(U\) of \(\delta\) supports a locally constant compactly
supported function \(\varphi\) whose nonzero set consists of regular points and
lies in \(U\), and for which
\[
  \operatorname{tr}\left(\left(\int_G\varphi(g)\rho(g)\,d\mu_G(g)\right) I\right)\ne 0.
\]
This is `Langlands.BaseChange.twistedDistribution` evaluated at \(\varphi\).
All field and representation spaces in the statement are in `Type 0`.

## Origin

In the proof of Proposition 4.11, printed pp. 129–130, especially the paragraph
following (4.21), Clozel uses nonvanishing of the twisted character on the regular
set to choose a regular-supported test with nonzero twisted trace. Lemme 4.10,
printed p. 128, needs sufficiently small support around a regular element with
represented norm to obtain association as in (4.15), printed p. 125.
The formulation here isolates the trace step for arbitrary local data in the
quasi-split model of `HarrisClozelPadicNonvanishing`. It makes the order of the
choices explicit. A nonzero locally constant character value on the open regular
set would suffice by integration on compact open neighbourhoods shrinking to that
point. The statement makes no assumption on a character density and requires
neither a unitary Haar measure nor a choice of associated test.

L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145,
`clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
