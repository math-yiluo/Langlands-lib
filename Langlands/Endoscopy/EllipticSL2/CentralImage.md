# Simultaneous elliptic SL₂ transfer with prescribed central sign

The normalization comes from Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Example 3.37 (pp. 74–75). The image criterion below is
derived from `TraceImage` and `CentralTests`.

## Criterion

Fix \(F=\mathbb R\) or a p-adic field, a Haar measure on \(\mathrm{SL}_2(F)\),
\(\varepsilon\in\mathbb C\) with \(\varepsilon^2=1\), and a group test
\(f_0\) satisfying \(f_0(-x)=\varepsilon f_0(x)\). Take an arbitrary indexed
family of nonsquares \(d_i\), allowing repeated square classes. Use the norm-one
tori \(T_i\), quadratic characters \(\kappa_i\), Borel Haar measures \(dt_i\),
pinning parameters \(t_i\), and lambda factors \(L_i\) from `realLambda` or
`padicLambda`, with a separate additive character parameter at each index.

`exists_realTransfers_central_iff` and `exists_padicTransfers_central_iff`
characterize families of torus tests \(g_i\) realized by one test \(f\) of
sign \(\varepsilon\) with the same regular stable integrals as \(f_0\), both
elliptic and split. The tests are smooth and compactly supported in the real
case and Schwartz–Bruhat in the p-adic case. The requirements `AllRealTransfers`
and `AllPadicTransfers` include the ordinary, genuine and compatible auxiliary
identities for all admissible choices of the orbit measures and class labels.

The necessary and sufficient condition `CentralTraceCompatible` is the
conjunction of two laws.

* At regular points of equal trace the values
  \(dt_i(T_i)g_i(z)/(\kappa_i(t_i)L_i)\) agree, including when the two indices
  coincide.
* At every torus point, \(g_i(-z)=\kappa_i(-1)\varepsilon g_i(z)\).

## Proof

The transfer equivalences turn the requirements into equalities with the
linear transfers \(T_i f\). The trace law for these transfers gives the first
condition. Central translation gives the second. Conversely, if \(T_i w=g_i\),
the second condition implies \(T_i(Jw)=\varepsilon T_i w\) for
\(Jw(x)=w(-x)\). Hence \(P=(1+\varepsilon J)/2\) preserves that target.

Over the reals, `exists_realTransfers_iff_traceCompatible` gives a simultaneous
preimage \(w\). Put \(k=(Pw-f_0)/2\) and take \(f=f_0+k-Rk\), where \(R\)
is real reflection. Reflection commutes with \(J\), preserves stable integrals
in the sense of `sameRealRegularIntegrals_of_reflection`, and negates every
transfer. Consequently \(f\) has sign \(\varepsilon\) and transfers to
\(T_i(Pw)\) for each index.

In the p-adic case choose finitely many representatives of the represented
square classes. The trace law implies inversion symmetry, so
`padicTransfer_prescribe` realizes their targets by \(w\) with \(w-f_0\) in
the span of dilation differences. Central translation commutes with dilation,
so \(Pw-f_0=P(w-f_0)\) lies in the same span. This gives the required stable
integrals for \(Pw\). Its transfers agree with the targets on the chosen
representatives. Trace compatibility and continuity then give equality at
every index by `TraceCompatible.eq_of_representatives`.
