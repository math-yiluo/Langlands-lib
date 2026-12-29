# The adelic kernel of a full covering test

Let $r>0$ and impose `KPMezoAssumptionOne` in rank $r+1$. For the
cover data $C$, let $p$ denote the infinite projection and $s$ its
homomorphic section `traceInfiniteMap`. The finite subgroup is the kernel
of $p$. The inverse to multiplication $(a,b)\mapsto s(a)b$ sends $z$ to
$(p(z),s(p(z))^{-1}z)$. Continuity in both directions gives
`traceProductHomeomorph`. The commutation of the section with the finite
subgroup gives the multiplicative `traceProductAssembly`.

`selectedAdelicKernel` multiplies the smooth compact infinite kernel by
the finite covering tensor of `selectedCoverFactors` in these coordinates.
It transforms by the inverse coefficient character because the central
coefficient group lies in the finite subgroup. If the selected set $V$ is
nonempty with tame complement and the selected functions are anti-genuine
Schwartz–Bruhat tests, `selectedCover_regular` and the product coordinates
give continuity and compact support.

For a finite right-invariant automorphic quotient measure, write $R$ for
the right action and $k$ for this kernel. With the same hypotheses on $V$
and the tests, `fullTraceTest_integral` gives the action on $x$ before
any central label projection as

$$
  m_V\,s_{\beta,\eta}\int k(z)R(z)x\,dz .
$$

Here $dz$ is `coverHaarMeasure`, $m_V$ is `selectedCoverMass` and
$s_{\beta,\eta}$ is `traceProductScale`, the positive scalar comparing the
pushforward of the infinite and finite Haar measures $\beta\times\eta$
with $dz$. This follows by applying `ProductAssembly.product_integral`
to `fullTraceTest_finite` from `KPSelectedCoverIntegral`. Neither Haar
conversion depends on the functions. The identity concerns an integrated
action and makes no trace-class assertion for that action.
