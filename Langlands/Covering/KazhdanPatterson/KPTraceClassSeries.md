# Finite geometric expansions as class series

`kpTraceClassSeries` extends the weighted terms of a finite list of rational matrices by zero to all rational conjugacy classes. The ambient group receives an injective homomorphism from the rational matrices whose image is the subgroup used for conjugacy. Thus ordinary conjugacy in the source agrees with twisted conjugacy for the identity automorphism by that subgroup.

If the representatives are distinct up to this conjugacy, `kpTraceClassSeries_hasSum` identifies the sum with the original finite sum by injective extension. `kpTraceClassSeries_support` reduces a support condition to the nonzero listed terms.

`kpTraceClassSeries_term` assumes the list covers every rational class whose ambient orbit meets the nonzero set of the test. On listed classes it applies invariance of the weighted term under rational conjugacy, allowing any compatible measures. On omitted classes a nonzero term would give a nonzero test value on the orbit, contradicting coverage. With existence of compatible measures at regular elliptic elements this yields `kpTraceClassSeries_represents`, the hypothesis for central averaging.
